"""Install the upstream routines in the staged panel and keep the dwell handoff."""
from pathlib import Path
from shutil import copyfile
from hashlib import sha256


def install(panel, replace, after):
    if sha256(Path("../firmware/panel/Glide.h").read_bytes()).hexdigest() != (
            "c4b897ce35d62e85333d1232a75b820a1204331126c329b6eefc5ec6691b124b"):
        raise SystemExit("Review changed glide source before staging the P4 implementation")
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
    block("    bool otherBetter =", "    if (nowShort) return OutOfReach;",
          "    candidate = glideKernel::qualify(otherAirport, otherSpareFt, spareFt, tight());\n")
    # A terrain query owns a saved missing flag. Always close it, even if a
    # previous batch already encountered a gap. Keep an unjudged stored field
    # out of the alternate chooser and the waypoint fallback.
    replace(glide, "out.partial = out.partial || ground.partial();",
            "out.partial = ground.partial() || out.partial;")
    replace(glide, "if (f.airport == except) continue;",
            "if (f.airport == except || !(f.spare.ft > -90000)) continue;")
    replace(glide, "if (f && f->spare.ft > -90000) {",
            "if (f && !(f->spare.ft > -90000)) return NAN;\n    if (f) {")
    # A cache miss can return a coarse height or sea level. Record each
    # miss before restoring the sweep-wide partial flag.
    terrain = panel / "Terrain.h"
    anchor = "    float top = fmaxf(fmaxf(metres(sample(level, i, j)), metres(sample(level, i, j + 1))),"
    replace(terrain, anchor + "\n", "    bool priorGap = missing;\n    missing = false;\n" + anchor + "\n")
    after("Terrain.h", "    glide::sweepSamples++;",
          "    bool gap = missing;\n    missing = priorGap || gap;\n    if (gap) return NAN;")
