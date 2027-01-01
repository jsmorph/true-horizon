"""Install the upstream routines in the staged panel and keep the dwell handoff."""
from pathlib import Path
from shutil import copyfile
from hashlib import sha256


def install(panel, replace, after):
    if sha256(Path("../firmware/panel/Glide.h").read_bytes()).hexdigest() != (
            "c4b897ce35d62e85333d1232a75b820a1204331126c329b6eefc5ec6691b124b"):
        raise SystemExit("Review changed glide source before staging the P4 implementation")
    copyfile("rv32/glide/Sample.h", panel / "Sample.h")
    copyfile("rv32/glide/Kernel.h", panel / "Kernel.h")
    copyfile("build/rv32/Glide.S", panel / "Glide.S")
    glide = panel / "Glide.h"
    after("Glide.h", '#include "History.h"', '#include "Kernel.h"')

    def block(start, end, replacement):
        s = glide.read_text()
        a = s.index(start)
        b = s.index(end, a)
        replace(glide, s[a:b], replacement)

    block("  // Ground covered for each unit", "  // Metres north and east", """  glideKernel::Path path(float bearing) const {
    float turn = isfinite(trackDeg) ? fabsf(turnTo(bearing, trackDeg)) : 0;
    float initial = isfinite(indicatedKt) && indicatedKt < glideKt ?
      trueKt(fmaxf(0, indicatedKt), altitudeFt) : tasKt();
    return glideKernel::solve(*this, bearing * degree, turn, initial);
  }
  float lossPerNm(float bearing) const {
    auto p = path(bearing);
    return p.rate ? float(p.rate) : INFINITY;
  }
  float startFt(float bearing) const {
    return float(int32_t(path(bearing).start) - 6553600) / 100;
  }
  float groundKt(float bearing) const { return path(bearing).speed / 10.f; }
  float spareFt(float bearing, float nm, float fieldFt) const {
    return path(bearing).spare(nm, fieldFt);
  }
""")
    block("  float loss = a.lossPerNm(bearing);", "\n}\n\nstruct Spare", """  return glideKernel::radial(a.path(bearing), ground, cosf(bearing * degree) * metresPerNm,
                             sinf(bearing * degree) * metresPerNm, stepNm);""")
    block("  Spare out;", "\n}\n\n// One field", """  return glideKernel::field<Spare>(a.path(bearing), ground, nm, north / fmaxf(nm, .001f),
                                   east / fmaxf(nm, .001f), fieldFt, stepNm);""")
    replace(glide, "out.reachNm[i] = fminf(raw[i], (before + 2 * raw[i] + after) / 4);",
            "out.reachNm[i] = glideKernel::smooth(before, raw[i], after) / 1000.f;")
    after("Glide.h", "  bool ground = false;  // The ground on the way, not the height on arrival, sets the figure.",
          "  uint32_t code = 0;  // Preserve the native margin separately from its display value.")
    replace(glide,"uint32_t now, uint16_t& candidate) {",
            "uint32_t now, uint16_t& candidate, uint32_t code = 0, uint32_t otherCode = 0) {")
    replace(panel / "GlideScreen.h", "p.another ? p.other.spare.ft : 0, now, candidate);",
            "p.another ? p.other.spare.ft : 0, now, candidate, p.now.spare.code, p.another ? p.other.spare.code : 0);")
    # A terrain query owns a saved missing flag. Always close it, even if a
    # previous batch already encountered a gap. Keep an unjudged stored field
    # out of the alternate chooser and the waypoint fallback.
    replace(glide, "out.partial = out.partial || ground.partial();",
            "out.partial = ground.partial() || out.partial;")
    replace(glide, "if (f.airport == except) continue;",
            "if (f.airport == except || !(f.spare.ft > -90000)) continue;")
    replace(glide, "if (f && f->spare.ft > -90000) {",
            "if (f && !(f->spare.ft > -90000)) return NAN;\n    if (f) {")
    # Glide sampling uses the selected resolution only. A cache miss never
    # substitutes an average from a parent tile.
    terrain = panel / "Terrain.h"
    source = terrain.read_text()
    a = source.index("  float operator()(float north, float east)", source.index("struct GlideGround"))
    b = source.index("  // Some of it came",a)
    replace(terrain,source[a:b],"""  uint32_t glideCode(float north, float east) const {
    float r = rowAt - north * perMetre;
    float c = colAt + east * perMetre / (cos0 - sin0 * north * (1 / radius));
    glide::sweepSamples++;
    uint32_t v = glideKernel::terrainCode(row0,col0,r,c,around(level),
      [this](uint32_t i, uint32_t j, uint32_t k) -> uint32_t {
        const Chunk* p = chunkAt(level,i,j);
        uint8_t state = p ? stateOf(p) : Loading;
        if (state == Present) return int32_t(p->heights[k])+32768;
        return state == Absent ? 32769u : 65536u;
      });
    if (v == glideKernel::gap) missing = true;
    return v;
  }
  float operator()(float north, float east) const {
    uint32_t value = glideCode(north,east);
    return value == glideKernel::gap ? NAN : (int32_t(value)-6553600)/100.f;
  }
""")
    block("    int top = -1, mine = -1;", "\n  }\n};\n\n// ---- While gliding", """    using namespace glideKernel;
    U keys[fieldCapacity] = {}, raw[fieldCapacity+1] = {};
    U mine = 0, prior = 0;
    if (r.fieldCount < 0 || r.fieldCount > fieldCapacity) return -1;
    for (int i = 0; i < r.fieldCount; ++i) {
      const auto& row = r.field[i];
      if (row.airport == noAirport || row.airport == except ||
          !(row.spare.ft > -90000 && row.spare.ft <= 200000)) continue;
      raw[i+1] = level(row.spare.code,row.spare.ft);
      if (row.airport == airport) mine = i+1;
      if (row.airport == rival) prior = i+1;
      keys[i] = glide_priority(raw[i+1],surfaceRank(row.airport),lengthRank(row.airport),
                               row.airport == airport,1);
    }
    U best = lo(glide_bestScan(0,0,0,0,0,0,r.fieldCount,keys));
    Pair action = glide_settleChoice(best,mine,raw[best],raw[mine],prior,rivalSince,now);
    U pick = lo(action);
    airport = pick ? r.field[pick-1].airport : noAirport;
    rival = hi(action) ? r.field[best-1].airport : noAirport;
    if (hi(action) == 2) rivalSince = now;
    return int(pick)-1;""")
    block("    bool want = on ? clear : set;", "\n  }\n};\n// A figure shown", """    using namespace glideKernel;
    Pair y = glide_hold(2*U(on)+U(timing),set,clear,onMs,offMs,since,now);
    since = hi(y);
    on = (lo(y)&2) != 0;
    timing = (lo(y)&1) != 0;
    return (lo(y)&4) != 0;""")
    block("    if (!isfinite(spare)) return Quiet;", "\n  }\n};\n\n// ---- Between the cores", """    using namespace glideKernel;
    candidate = noAirport;
    if (!(spare > -90000 && spare <= 200000)) return Quiet;
    U current = level(code,spare);
    U m = current, t = 65536;
    if (isfinite(last)) {
      U dt = now-at;
      Pair next = glide_filterStep(lo(bounds(spareFt,16,1600000)),lo(bounds(last,16,1600000)),
        lo(bounds(trendFps,64,65536)),current,dt < 200 ? 200 : dt > 5000 ? 5000 : dt);
      m = lo(next);
      t = hi(next);
    }
    at = now;
    last = (int32_t(current)-1600000)/16.f;
    spareFt = (int32_t(m)-1600000)/16.f;
    trendFps = (int32_t(t)-65536)/64.f;
    Pair gates = glide_thresholds(m,1);
    bool shortEdge = isShort.update(!lo(gates),hi(gates),3000,10000,now);
    U seconds = hi(bounds(fmaxf(0,fminf(240,secondsToGo)),1));
    Pair flags = glide_projection(m,t,seconds,isShort.on);
    bool shrinkEdge = shrinking.update(lo(flags),hi(flags),8000,20000,now);
    Pair out = glide_alert(m,2*U(isShort.on)+4*U(shortEdge),2*U(shrinking.on)+4*U(shrinkEdge));
    candidate = qualify(otherAirport,otherSpareFt,otherCode,m,lo(out));
    return Event(hi(out));""")
    replace(glide, "if (r.field[i].spare.ft >= (reaches(r.field[i].airport) ? 0 : 100)) next[count++] = r.field[i].airport;", """{
        using namespace glideKernel;
        float margin = r.field[i].spare.ft;
        if (margin > -90000 && margin <= 200000 &&
            lo(glide_thresholds(level(r.field[i].spare.code,margin),reaches(r.field[i].airport))))
          next[count++] = r.field[i].airport;
      }""")
