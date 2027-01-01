"""Suggest a proof script from the compiler output. Lean re-reads both
images, decodes each word and checks the handwritten postcondition."""
from pathlib import Path
from struct import iter_unpack

ARITY = dict(levels=2, pace=4, filterStep=5, thresholds=2, hold=7,
             projection=4, alert=3, eligible=4)


def generate(controllers, sites, output=Path("build/rv32/rv32/glide/Notify.lean")):
    for symbol in controllers:
        prove(symbol, controllers, sites, output.with_name(CONFIG[symbol][0]+".lean"))


# Script file, handwritten specification, namespace, packet words,
# frame words, packet register and the arity of each callable procedure.
CONFIG = {
    "notify": ("Notify", "NotifySpec", "", 13, 8, 11, ARITY),
    "flight": ("FlightRun", "FlightSpec", ".Aircraft", 15, 8, 10,
               dict(nearest=2, project=4, resolve=2, forward=2, wind=6,
                    quant=3, costs=4, start=3, permit=2)),
    "rank": ("RankRun", "ChoiceSpec", ".Rank", 6, 4, 10, dict(levels=2,priority=5)),
    "choose": ("ChooseRun", "ChoiceSpec", ".Choose", 53, 8, 10, dict(bestScan=7,settleChoice=7,thresholds=2)),
    "grid": ("GridRun", "TerrainSpec", ".Grid", 18, 4, 10, dict(quant=3,cell=5,vertex=4)),
    "field": ("FieldRun", "TerrainSpec", ".Field", 9, 4, 10, dict(point=7,plan=3,fieldScan=7)),
    "ray": ("RayRun", "TerrainSpec", ".Ray", 6, 4, 10, dict(horizonEnd=2,plan=3,rayScan=7)),
}


def prove(symbol, controllers, sites, output):
    _, spec, suffix, size, frame, base_reg, arities = CONFIG[symbol]
    namespace = "GlideRV.Bridge"+suffix
    returns = symbol != "notify"
    array = symbol in ("field", "ray", "choose")
    data_type = "Keys" if symbol == "choose" else "Extent" if symbol == "ray" else "Samples"
    alloc = 4*frame
    displacement = 2**32-alloc
    base, data = controllers[symbol]
    lines = [f"""import rv32.glide.{spec}
import rv32.glide.Calls
open P4
namespace {namespace}
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 24000000
def address : W := {base}
def image : List UInt8 := glideApp% {base} {len(data)}
def elf : List UInt8 := glideElf% {base} {len(data)}
theorem identical : image = elf ∧ image.length = {len(data)} := by decide +kernel
structure Installed (code : Code) : Prop where
  controller : Includes (fetch address image) code"""]
    for name in arities:
        lines.append(f"  {name} : Includes (fetch pc_{name} app_{name}) code")
    proof = ["  have h0 := start (c := context p σ code s) (pc := address) entry"]
    registers = {k: f"(regs s {k})" for k in range(32)}
    registers[0] = "0"
    slots = {k: f"((context p σ code s).input {k})" for k in range(size+frame)}
    outputs, calls, costs = [], [], []
    for j, (word,) in enumerate(iter_unpack("<I", data)):
        pc = base+4*j
        op, d, mode = word & 127, word >> 7 & 31, word >> 12 & 7
        a, b, k = word >> 15 & 31, word >> 20 & 31, word >> 20
        prev = f"h{j}"
        new = f"h{j+1}"
        found = f"(w{j} inc.controller)"
        decl = f"private theorem w{j} {{code}} (inc : Includes (fetch address image) code) : "
        if op == 103 and returns:
            assert pc+4 == base+len(data)
            lines.append(decl + f"""
    (code {pc}).bind decode = some ret :=
  decodeAt (pc := {pc}) (w := {word}) inc (by decide +kernel) (by decide +kernel)""")
            proof.append(f"  obtain ⟨t,ran,pos,f,z⟩ := {prev}.finish aligned {found} rfl")
            break
        if op == 111:
            name, caller, _ = sites[pc]
            assert caller == "horizon_"+symbol
            site = f"site_{pc}"
            lines.append(decl + f"""code {site}.pc = (Dwell.unpack {site}.app).head? :=
  (inc {pc} {word} (by decide +kernel)).trans (by decide +kernel)""")
            common = f"{site} {site}_good rfl {found}"
            if name == "dispatch":
                proof.append(f"  obtain ⟨t,ran,pos,f,z⟩ := {prev}.jump {common}")
                break
            arity = arities[name]
            args = [registers[i] for i in range(10, 10+arity)]
            out, call = f"y{len(outputs)}", f"call{len(outputs)}"
            outputs.append(out)
            calls.append(call)
            if name.endswith("Scan"):
                mode = str(name == "rayScan").lower()
                loop = "GlideRV.bestScan" if name == "bestScan" else f"(Stream.scan {mode})"
                costs.append(f"Stream.steps {loop} length")
                count = "samples.count" if name == "bestScan" else f"(samples.count {calls[-2]})"
                if symbol == "ray":
                    count = "(samples.planned call0 call1)"
                invoke = f"""{prev}.loop {common}
    {name}_file.2.2 inc.{name} samples.toStable rfl {args[-1]} rfl
    {count}"""
            else:
                costs.append("GlideRV."+name+".length+1")
                invoke = f"{prev}.call {common} {name}_file.2.2 inc.{name}"
            proof.append(f"""  obtain ⟨{out},{call},{new}⟩ := {invoke} [{','.join(args)}] (by
      intro t f
      simp only [{','.join(f'f {i} (by exact of_decide_eq_true rfl) {v} rfl' for i, v in enumerate(args, 10))}]
      {" " if name.endswith("Scan") else "rfl"})""")
            for i in [1,5,6,7,*range(10,18),*range(28,32)]:
                registers.pop(i, None)
            registers[10], registers[11] = out+".1", out+".2"
            continue
        if op in (3, 35):
            if op == 35:
                k = k // 32 * 32 + d
            assert mode == 2 and k % 4 == 0
            indexed = a != 2 and registers[a] != f"(regs s {base_reg})"
            assert not indexed or (op == 3 and symbol == "choose")
            index = k//4 + (size if a == 2 else 0)
            if op == 3:
                inst = f".lw (reg {d}) (reg {a}) (field 4096 {k})"
                expr = f"read layout {d} {a} {k} {index} {registers[a]} {found} (by exact of_decide_eq_true rfl) rfl rfl"
                if indexed:
                    indices = {slots[1]: "samples.incumbent", "y0.1": "(bestBound call0 samples.size)",
                               "y1.1": "(voteBound call1 (bestBound call0 samples.size) samples.incumbent)"}
                    idx, bound = next((i, h) for i, h in indices.items()
                                      if registers[a] == f"((regs s 10) + ({i} <<< 2))")
                    expr = f"""indexed layout {d} {a} {k} {idx} {found} (by exact of_decide_eq_true rfl)
    rfl (Nat.le_trans {bound} samples.size) (by
      intro j hj
      simp only [save]
      repeat' first | rfl | split <;> try omega)"""
                    registers[d] = f"((context p σ code s).input ({index}+{idx}.toNat))"
                else:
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
                tag, sym = {0: ("add", "+"), 1: ("mul", "*"), 32: ("sub", "-")}[word >> 25]
                k = 0
                val = f"({registers[a]} {sym} {registers[b]})"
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
    saved = ",".join(f"z.slots {i} (by exact of_decide_eq_true rfl)" for i in range(size))
    if returns:
        keep = [0,1,3,4,8,9,*range(18,28),2]
        cases = " ∨ ".join(f"j = {i}" for i in keep)
        names = "|".join("rfl" for _ in keep)
        proof.append(f"""  have sp : regs t 2 = regs s 2 := by
    have eq := f 2 (by decide) (regs s 2 + {displacement} + {alloc}) rfl
    rw [eq,UInt32.add_assoc,show ({displacement} : W)+{alloc} = 0 from rfl,UInt32.add_zero]
  let record : Record (context p σ code s).input{" xs" if array else ""} := ⟨{','.join(outputs+calls)}⟩
  refine ⟨record,t,{"counted ran (by unfold steps;omega)" if array else "ran"},pos,sp,?_,?_,z.outside,z.trace,z.reads⟩
  · intro j hj hc
    have cases : {cases} := by simp [caller] at hc;omega
    rcases cases with {names} <;> first | exact sp | exact f _ (by decide) _ rfl
  · change [{','.join(f'load32 t.mem ((context p σ code s).slot {i})' for i in range(size))}] = _
    rw [{saved}]
    rfl""")
    else:
        proof.append(f"""  let record : Record (context p σ code s).input{" xs" if array else ""} := ⟨{','.join(outputs+calls)}⟩
  refine ⟨record,t,ran,pos,f 2 (by decide) _ rfl,f 10 (by exact of_decide_eq_true rfl) _ rfl,f 11 (by exact of_decide_eq_true rfl) _ rfl,
    f 12 (by exact of_decide_eq_true rfl) _ rfl,f 13 (by exact of_decide_eq_true rfl) _ rfl,?_,z.outside,z.trace,z.reads⟩
  change [{','.join(f'load32 t.mem ((context p σ code s).slot {i})' for i in range(size))}] = _
  rw [{saved}]
  rfl""")
    lines.append(f"""
def steps{" (length : Nat)" if array else ""} : Nat := {j+1}+{'+'.join(costs)}

theorem {symbol}_image (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (inc : Installed code) (entry : s.pc = address){" (aligned : Address s)" if returns else ""}
    (layout : Layout (context p σ code s)){(" (xs : List W) (samples : "+data_type+" (context p σ code s) xs)") if array else ""} :
    ∃ (a : Record (context p σ code s).input{" xs" if array else ""}) (t : State),
      {"Returned" if returns else "Reached"} (context p σ code s) {"(steps xs.length)" if array else "steps"} a t := by""")
    lines.extend(proof)
    lines.extend(["end "+namespace, ""])
    output.write_text("\n".join(lines))
