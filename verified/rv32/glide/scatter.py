"""Proof scripts for the two post-judge copies in the recorded P4 build.

Specify the ABI independently of the image. Lean reads both byte views,
checks each instruction against this schedule, then proves the stores.
"""
from pathlib import Path

WINDOWS = [("Listed", 0x4010567c, 80), ("Destination", 0x40105b10, 60)]


def emit(name, start, size):
    listed = name == "Listed"
    yes = str(listed).lower()
    pieces, deps, ops, steps = [], [], [], []
    addr, delta, state = start, "s.pc", "s"

    def ins(n, decoder, instr, after, proof):
        nonlocal state, addr, delta
        i = len(pieces)
        pieces.append(f"def part{i} : Slice := ⟨{addr},glideApp% {addr} {n},glideElf% {addr} {n}⟩")
        deps.append(f"  at{i} : part{i}.loaded code")
        ops.append(f"""theorem op{i} {{code}} (h : Loaded code) :
    (code {addr}).bind {decoder} = some ({instr}) := by
  have check : part{i}.ok {n} = true ∧ part{i}.word.bind {decoder} = some ({instr}) := by decide +kernel
  exact (congrArg (Option.bind · {decoder}) h.at{i}).trans check.2""")
        steps.append(f"""  let t{i} := {after.replace('@',state)}
  have p{i} : Path p σ code {state} t{i} := by
    have op : (code {state}.pc).bind {decoder} = some ({instr}) := by
      change (code ({delta})).bind {decoder} = _
      rw [pc]
      exact op{i} linked
    {proof}""")
        state = f"t{i}"
        delta += f"+{n}"
        addr += n

    def stack(i):
        k = (168 if listed else 112)+4*i
        d = registers[i]
        source = f"read_stack h {i} (by decide)" if listed and i else "rfl"
        ins(2, "stackOp", f"{d},{k}",
            f"{{@.setX {d} (word s {yes} {i}) with pc := @.pc+2}}",
            f"exact stack_load op (h.stack {i} (by decide)) ({source})")

    registers = ([5, 31] if listed else [29, 28]) + [17, 16, 10, 11, 12] + (
        [7, 13, 14] if listed else [13, 14, 15])
    if listed:
        ins(4, "decode", ".lw 14 8 412", "next @ 14 (count s)", "exact read32 op rfl (h.index rfl)")
        ins(4, "decode", ".addi 15 0 40", "next @ 15 40", "apply single\n    rw [one op];rfl")
        stack(0)
        ins(4, "decode", ".mul 15 14 15", "next @ 15 (count s*40)", "apply single\n    rw [one op];rfl")
        ins(2, "short", ".addi 14 1", "Short.eval (.addi 14 1) @", "exact .half op")
        ins(4, "decode", ".sw 14 8 12 28", "store @ (countAt s) (count s+1)",
            "exact write32 op rfl rfl (h.index rfl)")
    for i in range(int(listed), 10):
        stack(i)
    if listed:
        ins(2, "short", ".add 15 8", "Short.eval (.add 15 8) @", "exact .half op")
    for i, d in enumerate(registers):
        k = (416 if listed else 920)+4*i
        ins(4, "decode", f".sw {d} {15 if listed else 8} {k//32} {k%32}",
            f"store @ (dst s {yes} {i}) (word s {yes} {i})",
            f"exact write32 op rfl rfl (h.writable {i} (by decide))")
    if addr != start+size:
        raise ValueError("wrong instruction coverage")
    joined = " |>.join ".join(f"p{i}" for i in range(len(pieces)))
    names = ",".join(f"part{i}" for i in range(len(pieces)))
    return "\n".join([f"namespace {name}", *pieces, f"def pieces := [{names}]",
                      "structure Loaded (code : Code) : Prop where", *deps, *ops,
                      f"""theorem copy_image (σ : Nat → W) {{p code s}}
    (linked : Loaded code) (pc : s.pc = {start}) (h : Ranges p s {yes}) :
    ∃ t, Stored p σ code s t {yes} {addr} := by""", *steps,
                      f"""  refine ⟨{state},{joined},?_,rfl⟩
  change {delta} = _
  rw [pc];rfl
end {name}"""])


if __name__ == "__main__":
    Path("build/rv32/rv32/glide/Scatter.lean").write_text("\n".join([
        "import rv32.glide.Copy", "open P4", "namespace GlideRV.Bridge.Glue.Work",
        "set_option maxHeartbeats 4900000", "set_option maxRecDepth 10500",
        *(emit(*spec) for spec in WINDOWS), "end GlideRV.Bridge.Glue.Work", ""]))
