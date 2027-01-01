"""Suggest a proof script from the compiler output. Lean re-reads both
images, decodes each word and checks the handwritten postcondition."""
from pathlib import Path
from struct import iter_unpack

ARITY = dict(levels=2, pace=4, filterStep=5, thresholds=2, hold=7,
             projection=4, alert=3, eligible=4)


def generate(controllers, sites, output=Path("build/rv32/rv32/glide/Notify.lean")):
    base, data = controllers["notify"]
    lines = [f"""import rv32.glide.NotifySpec
import rv32.glide.Calls
open P4
namespace GlideRV.Bridge
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 24000000
def address : W := {base}
def image : List UInt8 := glideApp% {base} {len(data)}
def elf : List UInt8 := glideElf% {base} {len(data)}
theorem identical : image = elf ∧ image.length = {len(data)} := by decide +kernel
structure Installed (code : Code) : Prop where
  controller : Includes (fetch address image) code"""]
    for name in ARITY:
        lines.append(f"  {name} : Includes (fetch pc_{name} app_{name}) code")
    proof = ["  have h0 := start (c := context p σ code s) (pc := address) entry"]
    registers = {k: f"(regs s {k})" for k in range(32)}
    registers[0] = "0"
    slots = {k: f"((context p σ code s).input {k})" for k in range(21)}
    outputs, calls, costs = [], [], []
    for j, (word,) in enumerate(iter_unpack("<I", data)):
        pc = base+4*j
        op, d, mode = word & 127, word >> 7 & 31, word >> 12 & 7
        a, b, k = word >> 15 & 31, word >> 20 & 31, word >> 20
        prev = f"h{j}"
        new = f"h{j+1}"
        found = f"(w{j} inc.controller)"
        decl = f"private theorem w{j} {{code}} (inc : Includes (fetch address image) code) : "
        if op == 111:
            name, caller, _ = sites[pc]
            assert caller == "horizon_notify"
            site = f"site_{pc}"
            lines.append(decl + f"""code {site}.pc = (Dwell.unpack {site}.app).head? :=
  (inc {pc} {word} (by decide +kernel)).trans (by decide +kernel)""")
            common = f"{site} {site}_good rfl {found}"
            if name == "dispatch":
                proof.append(f"  obtain ⟨t,ran,pos,f,z⟩ := {prev}.jump {common}")
                break
            arity = ARITY[name]
            args = [registers[i] for i in range(10, 10+arity)]
            out, call = f"y{len(outputs)}", f"call{len(outputs)}"
            outputs.append(out)
            calls.append(call)
            costs.append(name+".length+1")
            proof.append(f"""  obtain ⟨{out},{call},{new}⟩ := {prev}.call {common}
    {name}_file.2.2 inc.{name} [{','.join(args)}] (by
      intro t f
      simp only [{','.join(f'f {i} (by exact of_decide_eq_true rfl) {v} rfl' for i, v in enumerate(args, 10))}]
      rfl)""")
            for i in [1,5,6,7,*range(10,18),*range(28,32)]:
                registers.pop(i, None)
            registers[10], registers[11] = out+".1", out+".2"
            continue
        if op in (3, 35):
            if op == 35:
                k = k // 32 * 32 + d
            assert mode == 2 and k % 4 == 0
            assert a == 2 or registers[a] == "(regs s 11)"
            index = k//4 + (13 if a == 2 else 0)
            if op == 3:
                inst = f".lw (reg {d}) (reg {a}) (field 4096 {k})"
                expr = f"read layout {d} {a} {k} {index} {registers[a]} {found} (by exact of_decide_eq_true rfl) rfl rfl"
                registers[d] = slots[index]
            else:
                inst = f".sw (reg {b}) (reg {a}) (field 128 {k//32}) (reg {k})"
                expr = f"write layout {a} {b} {k} {index} {registers[a]} {registers[b]} {found} (by exact of_decide_eq_true rfl) rfl rfl rfl"
                slots[index] = registers[b]
        else:
            if op == 55:
                a, b, k, tag = 0, 0, word >> 12, "lui"
                val = str(k*4096)
            elif op == 51:
                tag, k = "sub", 0
                val = f"({registers[a]} - {registers[b]})"
            else:
                assert op == 19
                tag, sym = {0: ("addi", "+"), 1: ("slli", "<<<"),
                            5: ("srli", ">>>"), 7: ("andi", "&&&")}[mode]
                b = 0
                x = registers[a]
                imm = k if k < 2048 else k+2**32-4096
                val = f"({x} {sym} {imm})"
                if tag == "addi":
                    if not k:
                        val = x
                    elif x.isdigit():
                        val = str((int(x)+imm) % 2**32)
            inst = f"ALU.inst .{tag} {d} {a} {b} {k}"
            expr = f"alu .{tag} {d} {a} {b} {k} {registers[a]} {registers[b]} {found} (by exact of_decide_eq_true rfl) rfl rfl"
            registers[d] = val
        lines.append(decl + f"""
    (code {pc}).bind decode = some ({inst}) :=
  decodeAt (pc := {pc}) (w := {word}) inc (by decide +kernel) (by decide +kernel)""")
        proof.append(f"  have {new} := {prev}.{expr}")
    else:
        raise ValueError("no dispatch")
    saved = ",".join(f"z.slots {i} (by exact of_decide_eq_true rfl)" for i in range(13))
    proof.append(f"""  let record : Record (context p σ code s).input := ⟨{','.join(outputs+calls)}⟩
  refine ⟨record,t,ran,pos,f 2 (by decide) _ rfl,f 10 (by exact of_decide_eq_true rfl) _ rfl,f 11 (by exact of_decide_eq_true rfl) _ rfl,
    f 12 (by exact of_decide_eq_true rfl) _ rfl,f 13 (by exact of_decide_eq_true rfl) _ rfl,?_,z.outside,z.trace,z.reads⟩
  change [{','.join(f'load32 t.mem ((context p σ code s).slot {i})' for i in range(13))}] = _
  rw [{saved}]
  rfl""")
    lines.append(f"""
def steps : Nat := {j+1}+{'+'.join(costs)}

theorem notify_image (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (inc : Installed code) (entry : s.pc = address)
    (layout : Layout (context p σ code s)) :
    ∃ (a : Record (context p σ code s).input) (t : State),
      Reached (context p σ code s) steps a t := by""")
    lines.extend(proof)
    lines.extend(["end GlideRV.Bridge", ""])
    output.write_text("\n".join(lines))
