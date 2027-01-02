"""Install the upstream routines in the staged panel and keep the dwell handoff."""
from pathlib import Path
from os import environ
from shutil import copyfile
from hashlib import sha256


def install(panel, replace, after):
    if sha256(Path("../firmware/panel/Glide.h").read_bytes()).hexdigest() != (
            "c4b897ce35d62e85333d1232a75b820a1204331126c329b6eefc5ec6691b124b"):
        raise SystemExit("Review changed glide source before staging the P4 implementation")
    copyfile("rv32/glide/Sample.h", panel / "Sample.h")
    copyfile("rv32/glide/Kernel.h", panel / "Kernel.h")
    copyfile("vgc/include/vgc.h", panel / "vgc.h")
    if environ.get("VGC_HORIZON") == "1":
        # Do not compile a second copy of the released archive's symbols.
        (panel / "Glide.S").unlink(missing_ok=True)
    else:
        copyfile("build/rv32/Glide.S", panel / "Glide.S")
    for file in ("Transfer.S", "Transfer.h"):
        copyfile("rv32/glide/" + file, panel / file)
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
    replace(screen, text[start:end], """        auto& w = p.others.packet.watch;
        uint32_t seconds = glideKernel::hi(glideKernel::bounds(fmaxf(0,fminf(240,target->secondsToGo)),1));
        if (horizon_target(&w,target,seconds)) {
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
    # Direct writes into the exclusively owned back result. An interrupted
    # sweep retains the same back index until it completes.
    replace(glide, "  Result out;\n", "")
    replace(glide, "bool step(const Ask& ask, Ground& ground, int budget)",
            "bool step(const Ask& ask, Ground& ground, int budget, Result& out)")
    replace(glide, "int resultBack = 0, resultFront = 1, resultMiddle = 2;",
            "uint32_t resultBack = 0, resultFront = 1, resultMiddle = 2;")
    block("  if (!sweep->step(", "  return true;\n}", """  if (!sweep->step(a, ground, budget, results[resultBack])) return false;
  resultBack = horizon_publish(&resultMiddle,resultBack);
""")
    block("  if (!(__atomic_load_n(&resultMiddle", "  result = &results", """  uint32_t token = horizon_take(&resultMiddle,resultFront);
  if (!token) return false;
  resultFront = token & 3u;
""")
    replace(glide, "struct Field {\n  uint16_t airport", "struct Field {\n  uint32_t airport")
    replace(glide, "};\n// What the worker hands", "  uint32_t surface = 0, length = 0;\n};\n// What the worker hands")
    replace(glide, "struct Sweep {", """#include "Transfer.h"
inline int surfaceRank(uint16_t airport);
inline int lengthRank(uint16_t airport);
struct Sweep {""")
    after("Glide.h", "    f.airport = airport;",
          "    f.surface = surfaceRank(airport);\n    f.length = lengthRank(airport);")
    replace(glide, "struct Chooser {", "struct Chooser {\n  glideKernel::Selection packet;")
    replace(glide, "  Watch watch;\n", "")
    replace(screen, "  p.watch.begin();\n", "")  # p.others reset also resets its watch
    block("    int top = -1, mine = -1;", "\n  }\n};\n\n// ---- While gliding", """    using namespace glideKernel;
    static_assert(fieldCapacity == 12);
    prepareSelection(packet,r,except,airport,rival,rivalSince,now);
    auto& w = packet.w;
    horizon_choose(packet,packet.keys);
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
