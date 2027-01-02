"""Propose addresses. Lean independently loads both files and checks each claim."""
from pathlib import Path


def generate(blocks):
    src = ["import rv32.glide.Files","import rv32.glide.More","import rv32.glide.TileProof","import rv32.glide.Scaling","import rv32.glide.Root","import rv32.glide.Nearest", "namespace GlideRV", "set_option Elab.async false",
           "set_option maxRecDepth 50000", "set_option maxHeartbeats 6000000"]
    cases = []
    for name, (addr, data) in blocks.items():
        size = len(data)
        rule = (name[:1].upper() + name[1:]) + "Rule"
        mode = {"rayScan": "true", "fieldScan": "false"}.get(name)
        if name == "bestScan":
            contract = "Stream.Checked pc_bestScan app_bestScan bestScan BestRule"
            tactic, proof = "Stream.checkLoop", "best_correct"
        elif mode:
            contract = f"Stream.Checked pc_{name} app_{name} (Stream.scan {mode}) (Stream.ScanRule {mode})"
            tactic, proof = "Stream.checkLoop", f"Stream.scan_correct {mode}"
        else:
            contract = f"Verified pc_{name} app_{name} {name} {rule}"
            tactic, proof = "verify", f"{name}_correct"
        cases.append(f'("{name}", {addr}, app_{name})')
        src.append(f"""
def pc_{name} : W := {addr}
def app_{name} : List UInt8 := glideApp% {addr} {size}
def elf_{name} : List UInt8 := glideElf% {addr} {size}
theorem {name}_file :
    app_{name} = elf_{name} ∧ app_{name}.length = {size} ∧
    {contract} := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  apply {tactic}
  · decide +kernel
  · decide +kernel
  · exact {proof}

#print axioms {name}_file
open Lean in
run_cmd do
  for ax in ← collectAxioms ``{name}_file do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {{ax}} in {name}_file"
""")
    src += ["def images : List (String × W × List UInt8) := [", ",\n".join(cases) + "]",
            "end GlideRV", ""]
    Path("build/rv32/rv32/glide/Linked.lean").write_text("\n".join(src))
