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
link["require"](set(calls) == set(blocks) and len(blocks) == 9, "incomplete call corpus")
frame_count = len((out / "frames").read_text().splitlines())
regions = {f"glide_{name}": record(addr, code, f"GlideRV.{name}_file", calls[name])
           for name, (addr, code) in blocks.items()}
regions["dispatch"] = record(start-52, pack("<66I", *words), "Dwell.exact_image", frame_count)
data = dict(target="core-p4-glide", lean="4.36.0",
            leanexe="390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34",
            wamr="47c7c85ac21f240a878026af603e032065d183fb",
            elf_sha256=digest(app / "panel.ino.elf"), app_sha256=digest(app / "panel.ino.bin"),
            model_sha256=digest(out / "rv32/glide/Machine.lean"),
            wasm_catalog_sha256=digest("runtime/modules.sha256"),
            calls_sha256=digest(out / "calls"), frames_sha256=digest(out / "frames"),
            traces=["GlideRV.ray_image", "GlideRV.minimum_image"],
            model_comparisons=["GlideRV." + name + "_reference" for name in
                               ("wind", "costs", "start", "point", "ray", "smooth")], regions=regions)
(out / "glide-evidence.json").write_text(json.dumps(data, indent=2) + "\n")
print("Recorded the checked regions in build/rv32/glide-evidence.json")
