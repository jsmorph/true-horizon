"""Record identities after the Make target has checked the images and replayed calls."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path
from struct import pack


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def record(addr, code, theorem, count):
    return dict(theorem=theorem, address=hex(addr), bytes=len(code),
                sha256=sha256(code).hexdigest(), little_endian=code.hex(), replay_calls=count)


link = run_path("rv32/link.py")
app, blocks = link["app"], {}
_, start, _, words = link["image"](blocks)
out = Path("build/rv32")
calls = Counter(row.split()[0] for row in (out / "calls").read_text().splitlines())
link["require"](set(calls) == set(blocks) and len(blocks) == len(link["leaves"]), "incomplete call corpus")
frame_count = len((out / "frames").read_text().splitlines())
regions = {f"glide_{name}": record(addr, code, f"GlideRV.{name}_file", calls[name])
           for name, (addr, code) in blocks.items()}
regions["dispatch"] = record(start-52, pack("<66I", *words), "Dwell.exact_image", frame_count)
targets = {int(entry["address"], 16): name for name, entry in regions.items()}
sites = run_path("rv32/glide/calls.py")["locate"](app, targets)
callsites = [dict(pc=hex(pc), target=name, caller=caller, little_endian=pack("<I", insn).hex(),
                  theorem=f"GlideRV.site_{pc}_good") for pc, (name, caller, insn) in sites.items()]
data = dict(target="core-p4-glide", lean="4.36.0",
            leanexe="390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34",
            wamr="47c7c85ac21f240a878026af603e032065d183fb",
            elf_sha256=digest(app / "panel.ino.elf"), app_sha256=digest(app / "panel.ino.bin"),
            model_sha256=digest(out / "rv32/glide/Machine.lean"),
            wasm_catalog_sha256=digest("runtime/modules.sha256"),
            calls_sha256=digest(out / "calls"), frames_sha256=digest(out / "frames"),
            staged_sha256={file: digest(app.parent / "firmware/panel" / file)
                           for file in ("Glide.h", "GlideScreen.h", "Terrain.h", "Kernel.h", "Sample.h", "Glide.S")},
            direct_calls=callsites,
            traces=["GlideRV." + name for name in
                    ("transfer", "return_image", "loop_return_image", "ray_image", "minimum_image",
                     "best_image", "planned_image", "field_image", "radial_image", "quant_image",
                     "solve_image", "flight_bound", "components_image", "levels_image",
                     "grid_image", "corner_image", "peak_image", "clearance_image", "gap_image", "progress",
                     "election_image", "no_short_winner", "watch_image", "dispatch_image",
                     "profile_image", "panel_image", "unopposed_image", "cell_envelope",
                     "interval_clearance", "minimum_bound")],
            model_comparisons=["GlideRV." + name + "_reference" for name in
                               ("wind", "costs", "start", "point", "ray", "smooth")], regions=regions)
(out / "glide-evidence.json").write_text(json.dumps(data, indent=2) + "\n")
print("Recorded the checked regions in build/rv32/glide-evidence.json")
