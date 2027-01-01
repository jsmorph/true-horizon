"""Stage an instrumented panel from tracked sources. Keep the stock sketch untouched."""
from pathlib import Path
from shutil import copyfile
from subprocess import check_output
from sys import argv

backend, = argv[1:]
if backend not in ("wasm", "native"):
    raise SystemExit("Expected wasm or native")
build = Path("build/runtime")
root = build / backend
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


for name in ["Backend.h", "History.h", "Shadow.h", "Wamr.cpp" if backend == "wasm" else "native.c"]:
    copyfile(Path("runtime") / name, panel / name)
asset = "ChooserBytes.h" if backend == "wasm" else "ChooserC.inc"
copyfile(build / asset, panel / asset)

after("Glide.h", '#include "Psram.h"', '#include "History.h"')
after("Glide.h", '  Chooser chooser;', '  chooserShadow::History primaryShadow, alternateShadow;')
engine = "Wasm" if backend == "wasm" else "Native"
after("GlideScreen.h", "#pragma once", f'''#include "Shadow.h"
#include "Backend.h"
namespace chooserShadow {{
inline {engine} engine;
inline Stats primary, alternate;
}}''')
after("GlideScreen.h", "  p.others = glide::Chooser();", "  p.alternateShadow = {};")
after("GlideScreen.h", "    int best = p.chooser.update(r, now);",
      "    chooserShadow::primary.observe(chooserShadow::engine, p.primaryShadow, r, now, best);")
after("GlideScreen.h", "        int other = p.others.update(r, now, p.airport);",
      "        chooserShadow::alternate.observe(chooserShadow::engine, p.alternateShadow, r, now, other, p.airport);")
after("panel.ino", "  initPanel();",
      f'  Serial.printf("PANEL SHADOW {backend} ready=%d\\n", int(chooserShadow::engine.begin()));')
after("panel.ino", "      multi_heap_info_t dma, internal;",
      '      chooserShadow::primary.report("primary");\n      chooserShadow::alternate.report("alternate");')

replace(root / "tests/RenderScreens.cpp", "int main(int argc, char** argv) {",
        "int runScreens(int argc, char** argv) {")
