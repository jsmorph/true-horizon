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
    return p.rate() ? float(p.rate()) : INFINITY;
  }
  float startFt(float bearing) const {
    return float(int32_t(path(bearing).start()) - 6553600) / 100;
  }
  float groundKt(float bearing) const { return path(bearing).speed() / 10.f; }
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
    copyfile("rv32/glide/Notify.h", panel / "Notify.h")
    after("GlideScreen.h", '#include "Decide.h"', '#include "Notify.h"')
    screen = panel / "GlideScreen.h"
    text = screen.read_text()
    start = text.index("        uint16_t candidate = noAirport;")
    end = text.index("dwell::dispatch(p, now, candidate, fallback);", start)
    end += len("dwell::dispatch(p, now, candidate, fallback);")
    replace(screen, text[start:end], """        if (p.now.spare.code && isfinite(p.now.spare.ft)) {
          auto& w = p.others.packet.watch;
          w.margin = p.now.spare.code;
          w.seconds = glideKernel::hi(glideKernel::bounds(fmaxf(0,fminf(240,p.now.secondsToGo)),1));
          horizon_notify(p,w);
          p.spareFt = p.spare.update((int32_t(w.smooth)-1600000)/16.f);
        }""")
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
    replace(glide, "struct Chooser {", "struct Chooser {\n  glideKernel::Selection packet;")
    replace(glide, "  Watch watch;\n", "")
    replace(screen, "  p.watch.begin();\n", "")  # p.others reset also resets its watch
    block("    int top = -1, mine = -1;", "\n  }\n};\n\n// ---- While gliding", """    using namespace glideKernel;
    static_assert(fieldCapacity == 12);
    U keys[fieldCapacity] = {};
    auto& w = packet.w;
    for (U& x : w) x = 0;
    for (int j = 0; j <= fieldCapacity; ++j) w[18+j] = noAirport;
    U mine = 0, prior = 0;
    if (r.fieldCount < 0 || r.fieldCount > fieldCapacity) {
      packet.watch.now = now;
      packet.watch.airport = noAirport;
      packet.watch.other = 0;
      return -1;
    }
    for (int i = 0; i < r.fieldCount; ++i) {
      const auto& row = r.field[i];
      if (row.airport == noAirport || row.airport == except ||
          !(row.spare.ft > -90000 && row.spare.ft <= 200000)) continue;
      U code = row.spare.code ? row.spare.code :
        1800000000u + 125u*lo(bounds(row.spare.ft,16,1600000));
      U rank[6] = {code,U(surfaceRank(row.airport)),U(lengthRank(row.airport)),U(row.airport == airport)};
      horizon_rank(rank);
      w[5+i+1] = rank[4];
      keys[i] = rank[5];
      w[18+i+1] = row.airport;
      w[36+i+1] = row.spare.code;
      if (row.airport == airport) mine = i+1;
      if (row.airport == rival) prior = i+1;
    }
    w[0] = r.fieldCount;
    w[1] = mine;
    w[2] = prior;
    w[3] = rivalSince;
    w[4] = now;
    horizon_choose(packet,keys);
    airport = w[34];
    rival = w[33] ? w[35] : noAirport;
    if (w[33] == 2) rivalSince = now;
    return int(w[32])-1;""")
    block("struct Watch {", "\n// ---- Between the cores", "using Watch = glideKernel::Watch;\n")
    replace(glide, "if (r.field[i].spare.ft >= (reaches(r.field[i].airport) ? 0 : 100)) next[count++] = r.field[i].airport;", """{
        using namespace glideKernel;
        float margin = r.field[i].spare.ft;
        if (margin > -90000 && margin <= 200000 &&
            lo(glide_thresholds(level(r.field[i].spare.code,margin),reaches(r.field[i].airport))))
          next[count++] = r.field[i].airport;
      }""")
