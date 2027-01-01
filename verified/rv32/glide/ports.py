"""Propose fetch goals for the native glue. Lean decodes both file views
and checks the actual control flow separately in the hand-written proofs."""
from pathlib import Path
from struct import iter_unpack

SIZES = dict(publish=4, take=7, target=15, fill=107)


def instruction(w):
    op, d, mode, a, b, k = w & 127, w >> 7 & 31, w >> 12 & 7, w >> 15 & 31, w >> 20 & 31, w >> 20
    if op == 0x2f:
        return f".swap {d} {a} {b}"
    if op == 0x67:
        return "ret"
    if op == 3:
        return f".lw {d} {a} {k}"
    if op == 35:
        return f".sw {b} {a} {k//32} {d}"
    if op == 99:
        return f".beq {a} {b} {w>>31} {w>>25 & 63} {d//2} {d%2}"
    if op == 111:
        return f".jal {d} {w>>31} {w>>21 & 1023} {w>>20 & 1} {w>>12 & 255}"
    if op == 55:
        return f".lui {d} {w>>12}"
    if op == 51:
        tag = {(0, 0): "add", (32, 0): "sub", (1, 0): "mul", (0, 3): "sltu", (0, 7): "and"}[k//32, mode]
        return f".{tag} {d} {a} {b}"
    if op == 19:
        tag = {0: "addi", 3: "sltiu", 6: "ori", 7: "andi"}[mode]
        return f".{tag} {d} {a} {k}"
    raise ValueError(f"unexpected instruction {w:#x}")


def generate(controllers, dest=Path("build/rv32/rv32/glide/Ports.lean")):
    lines = ["import rv32.glide.Wire", "open P4", "namespace GlideRV.Bridge",
             "set_option Elab.async false", "set_option maxHeartbeats 4000000", "set_option maxRecDepth 30000"]
    for name, n in SIZES.items():
        base, data = controllers[name]
        if len(data) != 4*n:
            raise ValueError(f"review changed {name} body")
        lines.append(f"""
namespace {name.title()}
def pc : W := {base}
def image : List UInt8 := glideApp% {base} {4*n}
def elf : List UInt8 := glideElf% {base} {4*n}
theorem identical : image = elf ∧ image.length = {4*n} := by decide +kernel
abbrev Installed (code : Code) := Includes (fetch pc image) code""")
        for i, (w,) in enumerate(iter_unpack("<I", data)):
            term = instruction(w)
            lines.append(f"""theorem d{i} {{code}} (inc : Installed code) :
    (code {base+4*i}).bind decode = some ({term}) :=
  decodeAt (pc := {base+4*i}) (w := {w}) inc (by decide +kernel) (by decide +kernel)""")
        if name == "fill":
            # The actual JAL is checked against the separately linked rank entry.
            word = int.from_bytes(data[300:304], "little")
            lines.append(f"""def site (target : W) : Site := ⟨{base+300},target,glideApp% {base+300} 4,
    glideElf% {base+300} 4,{word>>31},{word>>21 & 1023},{word>>20 & 1},{word>>12 & 255}⟩
theorem linked {{code}} (inc : Installed code) (target : W) :
    code (site target).pc = (Dwell.unpack (site target).app).head? :=
  (inc {base+300} {word} (by decide +kernel)).trans rfl""")
        lines.append(f"end {name.title()}")
    dest.write_text("\n".join(lines+["end GlideRV.Bridge", ""]))
