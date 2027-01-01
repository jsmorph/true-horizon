"""Locate compiler handoff windows by the direct calls around them.

Only names and candidate ranges come from this script. Lean extracts both
file views, checks the destinations and decodes every intervening instruction.
"""
from pathlib import Path
from runpy import run_path

link = run_path("rv32/link.py")
controllers = {}
link["image"]({}, controllers)
sites = run_path("rv32/glide/calls.py")["locate"](
    link["app"], {addr: name for name, (addr, _) in controllers.items()})


def pcs(name, n):
    found = [pc for pc, (to, _, _) in sites.items() if to == name]
    if len(found) != n:
        raise ValueError(f"review {name} callers")
    return found


def call(pc, name):
    if sites[pc][0] != name or sites[pc][2] >> 32:
        raise ValueError(f"expected direct call to {name} at {pc:#x}")
    return f"site_{pc}"


def piece(pc, size):
    return f"⟨{pc},glideApp% {pc} {size},glideElf% {pc} {size}⟩"


def ballot(a):
    return (f"⟨{call(a, 'fill')},{piece(a+4, 2)},{piece(a+6, 4)},"
            f"{call(a+10, 'choose')}⟩")


a, b = pcs("fill", 2)
c, = pcs("target", 1)
output = f"""import rv32.glide.Mixed
namespace GlideRV.Bridge.Glue
def gate (first : Bool) : Pairing :=
  if first then {ballot(a)}
  else {ballot(b)}
def forward : Forward :=
  ⟨{call(c,'target')},{piece(c+4,4)},{piece(c+8,2)},{piece(c+10,2)},{call(c+12,'notify')}⟩
"""
Path("build/rv32/rv32/glide/Windows.lean").write_text(output+"end GlideRV.Bridge.Glue\n")

# The compiler generates a worker post and a synchronous post, plus one
# consumer which converts a positive exchange into the current Result*.
raw = (link["app"] / "panel.ino.elf").read_bytes()
instruction = run_path("rv32/glide/ports.py")["instruction"]
extra = ["import rv32.glide.Mixed", "open P4", "namespace GlideRV.Bridge.Glue",
         "set_option maxHeartbeats 2800000"]


def pins(label, pc, name, widths):
    start = sites[pc][2].to_bytes(4, "little")
    if raw.count(start) != 1:
        raise ValueError("ambiguous call")
    offset = raw.index(start)
    extra.append(f"namespace {label}\ndef site : Site := {call(pc, name)}")
    fields, facts = ["  enter : here site code"], []
    for i, (delta, n) in enumerate(widths):
        a = pc+delta
        extra.append(f"def part{i} : Slice := {piece(a,n)}")
        fields.append(f"  at{i} : part{i}.loaded code")
        w = int.from_bytes(raw[offset+delta:offset+delta+n], "little")
        if n == 2:
            if w >> 12 == 8 and w % 4 == 2:
                inst = f".mv {(w >> 7) & 31} {(w >> 2) & 31}"
            else:
                inst = {0x890d: ".andi 2 3", 0x4b05: ".li 22 1", 0x993e: ".add 18 15",
                        0x6641: ".lui 12 16", 0x167d: ".addi 12 63"}[w]
            decode = "short"
        else:
            inst, decode = instruction(w), "decode"
        facts.append(f"""theorem op{i} {{code}} (h : Loaded code) :
    (code {a}).bind {decode} = some ({inst}) := by
  have x : part{i}.ok {n} = true ∧ part{i}.word.bind {decode} = some ({inst}) := by decide +kernel
  exact (congrArg (Option.bind · {decode}) h.at{i}).trans x.2""")
    extra.append("structure Loaded (code : Code) : Prop where\n"+"\n".join(fields))
    extra.extend(facts)
    extra.append(f"end {label}")


a, b = pcs("publish", 2)
c, = pcs("take", 1)
pins("Local", a, "publish", [(4,4)])
pins("Worker", b, "publish", [(4,4),(8,4),(12,4)])
pins("Reader", c, "take", [(-8,4),(-4,4),(4,4),(8,2),(10,4),(14,4),(18,4),
                         (22,4),(26,4),(30,4),(34,2),(36,2),(38,4)])
a, b = pcs("fill", 2)
c, = pcs("target", 1)
pins("Primary", a, "fill", [(-22,4),(-18,4),(-14,2),(-12,2),(-10,2),(-8,2),(-6,2),(-4,4)])
pins("Alternate", b, "fill", [(-38,4),(-34,2)] +
     [(i,4) for i in range(-32,-4,4)] + [(-4,2),(-2,2)])
pins("WatchArgs", c, "target", [(-6,2),(-4,2),(-2,2)])
Path("build/rv32/rv32/glide/Pins.lean").write_text("\n".join(extra+["end GlideRV.Bridge.Glue",""]))
