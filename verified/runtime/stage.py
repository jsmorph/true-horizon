"""Stage an instrumented panel from tracked sources. Keep the stock sketch untouched."""
import re
from pathlib import Path
from shutil import copyfile
from subprocess import check_output, run
from sys import argv
from os import environ
from catalog import modules

backend, = argv[1:]
if backend not in ("wasm", "native", "paired", "dwell", "glide"):
    raise SystemExit("Expected wasm, native, paired, dwell or glide")
scope = environ.get("SCOPE", "runtime")
if scope not in ("core", "runtime"):
    raise SystemExit("Expected runtime or core")
core = scope == "core"
if backend in ("dwell", "glide") and not core:
    raise SystemExit(f"The {backend} build requires SCOPE=core")
build = Path("build") / scope
sim = environ.get("VGC_SIM", "0") == "1"
if sim and (backend != "glide" or environ.get("VGC_HORIZON") != "1"):
    raise SystemExit("VGC_SIM requires the VGC glide backend")
root = build / ("vgc-demo" if sim else backend)
panel = root / "firmware/panel"
sources = check_output(["git", "-C", "..", "ls-files", "-z", "--", "firmware/panel",
                        "firmware/libraries/PodLink", "firmware/libraries/CabinV2",
                        "tests/RenderScreens.cpp", "tests/data"])
for name in sources.decode().split("\0"):
    if name:
        dest = root / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        copyfile(Path("..") / name, dest)


def replace(path, anchor, replacement):
    text = path.read_text()
    if text.count(anchor) != 1:
        raise SystemExit(f"Review changed panel integration point in {path} at {anchor!r}")
    path.write_text(text.replace(anchor, replacement))


def after(file, line, addition):
    replace(panel / file, line + "\n", line + "\n" + addition + "\n")


runtime = ["Backend.h", "History.h", "Shadow.h"]
assets = ["Catalog.h"]
if backend != "native":
    runtime.append("Wamr.cpp")
    assets.append("Images.inc")
if backend in ("native", "paired"):
    runtime.append("native.c")
    assets.append("Native.inc")
    assets += [m.name + ".inc" for m in modules(True)] if core else ["ChooserC.inc"]
for name in runtime:
    copyfile(Path("runtime") / name, panel / name)
if core:
    run(["node", "runtime/probes.mjs"], check=True)
    assets.append("Probes.inc")
    copyfile("runtime/PanelCore.h", panel / "PanelCore.h")
for asset in assets:
    copyfile(build / asset, panel / asset)

after("Glide.h", '#include "Psram.h"', '#include "History.h"')
after("Glide.h", '  Chooser chooser;', '  chooserShadow::History primaryShadow, alternateShadow;')
engine = "Wasm" if backend in ("dwell", "glide") else backend.capitalize()
after("PanelScreens.h", '#include "Glass.h"', f'''#include "Backend.h"
namespace chooserShadow {{ inline {engine} engine; }}
''' + ('#include "PanelCore.h"' if core else ''))
after("GlideScreen.h", "#pragma once", '''#include "Shadow.h"
namespace chooserShadow { inline Stats primary, alternate; }''')
after("GlideScreen.h", "  p.others = glide::Chooser();", "  p.alternateShadow = {};")
after("GlideScreen.h", "    int best = p.chooser.update(r, now);",
      "    chooserShadow::primary.observe(chooserShadow::engine, p.primaryShadow, r, now, best);")
after("GlideScreen.h", "        int other = p.others.update(r, now, p.airport);",
      "        chooserShadow::alternate.observe(chooserShadow::engine, p.alternateShadow, r, now, other, p.airport);")
start = "core.start()" if core else "engine.begin()"
after("panel.ino", "  initPanel();",
      f'  Serial.printf("PANEL SHADOW {backend} ready=%d\\n", int(chooserShadow::{start}));')
after("panel.ino", "      multi_heap_info_t dma, internal;",
      '      chooserShadow::primary.report("primary");\n      chooserShadow::alternate.report("alternate");' +
      ('\n      chooserShadow::core.report();' if core else ''))

replace(root / "tests/RenderScreens.cpp", "int main(int argc, char** argv) {",
        "int runScreens(int argc, char** argv) {")

if core:
    after("GlideScreen.h", "  p.alternateShadow = {};", "  chooserShadow::core.resetOffers();")
    if backend in ("dwell", "glide"):
        from runpy import run_path
        run_path("rv32/stage.py")["install"](panel, replace, after)
        if backend == "glide":
            run_path("rv32/glide/stage.py")["install"](panel, replace, after)
    else:
        replace(panel / "GlideScreen.h", "        p.spareFt = p.spare.update(p.watch.spareFt);", """
        bool qualifies = p.another && p.watch.tight() && p.other.spare.ft >= p.watch.spareFt + 500;
        chooserShadow::core.alternative(now, qualifies ? chooserShadow::key(p.other.airport) : 0,
                                        e == OutOfReach, e == Better);
        p.spareFt = p.spare.update(p.watch.spareFt);""")
    after("Approach.h", "    float half = fminf(fabsf(change), 120) * .5f * .0174533f;",
          "    chooserShadow::core.turn(groundKt, change, radius * tanf(half));")
    after("Approach.h", "          float width = 2 * fmaxf(groundKt, 60) / 188.5f;",
          "          chooserShadow::core.hold(groundKt, s.holdLegNm, s.holdMinutes, leg, width);")
    reset = "  airGroundState = AirGround{};"
    feed = panel / "AirFeed.h"
    if feed.read_text().count(reset) != 2:
        raise SystemExit("Review AirFeed resets")
    feed.write_text(feed.read_text().replace(reset, reset + "\n  chooserShadow::core.resetFlight();"))
    after("PanelActions.h", "                          s.heightSource != HeightSource::None && isfinite(s.heightFt) ? float(s.heightFt) : NAN, now);",
          """  if (drivingMode) chooserShadow::core.resetFlight(AirGround::Ground);
  else if (!(s.sim && (simSettling || now - jumpedAt < 3000)))
    chooserShadow::core.air(now, s.ias ? s.iasKt : NAN, s.gs ? s.gsKt : NAN,
                            s.heightSource != HeightSource::None ? float(s.heightFt) : NAN,
                            airGroundState.flyingKt, airGroundState.state);""")
    after("TrafficView.h", "  for (traffic::Aircraft& a : table->list) {",
          """    static_assert(traffic::Table::most == 64);
    auto slot = unsigned(&a - table->list);
    if (!watch || !table->placed(a, now)) chooserShadow::core.forget(s.sim, slot);""")
    after("TrafficView.h", "    if (!watch) a.alerted = false;",
          "    if (watch) chooserShadow::core.traffic(s.sim, slot, a.icao, now, isfinite(seconds), a.alerted);")
    # Keep the interpreter on the panel task. CabinSensors.cpp also
    # includes the selector header and must never call the shadow.
    replace(panel / "AirFeed.h", "  altitudeFeed.update(millis(), podOk,",
            """  const unsigned prior = unsigned(altitudeFeed.selector.source);
  const uint32_t sampleTime = millis();
  altitudeFeed.update(sampleTime, podOk,""")
    after("AirFeed.h", "  altitudeSource = altitudeFeed.source;",
          """  chooserShadow::core.altitude(podOk && isfinite(podHpa), cabinOk && isfinite(pressure.hPa),
                               prior, sampleTime - altitudeFeed.selector.podSince,
                               unsigned(altitudeFeed.selector.source));""")
    # The desktop fixture also simulates a power cycle outside AirFeed.
    replace(root / "tests/RenderScreens.cpp", reset,
            reset + "\n  chooserShadow::core.resetFlight();")
    after("FlightDirector.h", "    Escape choice = chooseEscape(in, gliding, side);",
          """    chooserShadow::core.escape(in.climbClearFt, in.leftClearFt, in.rightClearFt,
                               isfinite(in.heading), gliding,
                               choice == EscapeTurn ? (side < 0 ? 2 : 3) : int(choice));""")
    after("TrafficView.h", "      seconds = traffic::threatSeconds(e, limits);",
          """      chooserShadow::core.advisory(&limits == &traffic::lowLimits, e.northNm, e.eastNm,
                                   e.northKt, e.eastKt, e.relativeFt, e.relativeFpm, isfinite(seconds));""")

    # These assignments are explicit fixture inputs between calls, including
    # forcing flight with no height and no previous dwell. Supply the same
    # initial state to both engines. Never synchronize from a computed answer.
    scenes = root / "tests/RenderScreens.cpp"
    text, count = re.subn(r"airGroundState\.state = (AirGround::\w+|state|stateWas);",
                          r"do { \g<0> chooserShadow::core.resetFlight(\1); } while (false);",
                          scenes.read_text())
    save = "const AirGround groundWas = airGroundState;"
    restore = "airGroundState = groundWas;"
    if count != 16 or text.count(save) != 2 or text.count(restore) != 2:
        raise SystemExit("Review forced flight states in the renderer")
    text = text.replace(save, save + " const auto shadowWas = chooserShadow::core.flight;")
    scenes.write_text(text.replace(restore, restore + " chooserShadow::core.flight = shadowWas;"))

if sim:
    # Preserve declarations and the WAMR observer; only substitute the native
    # asm-goto continuation block, which is specific to the target compiler.
    path = panel / "Decide.h"
    text = path.read_text()
    anchor = "__attribute__((noipa, aligned(4)"
    if text.count(anchor) != 1:
        raise SystemExit("Review desktop dwell dispatcher")
    path.write_text(text[:text.index(anchor)] + Path("vgc/sim/Decide.inc").read_text())
