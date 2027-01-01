"""Recheck the existing dwell branch and memory proofs under the P4 ISA.
Retain both models so the original reference remains independently usable."""
from pathlib import Path

dest = Path("build/rv32/rv32")
text = ["import rv32.glide.Run", "import Horizon.Better"]
for unit in "Steps Linked Words Memory Paths Effects Correct Entry History Boundary".split():
    src = dest if unit == "Linked" else Path("rv32")
    for line in (src / (unit+".lean")).read_text().splitlines():
        if line.startswith(("import ", "deriving instance DecidableEq for Instr")):
            continue
        text.append(line.replace("LeanExe.RV32", "P4").replace("namespace Dwell", "namespace Board").replace("end Dwell", "end Board"))
(dest / "glide/Board.lean").write_text("\n".join(text)+"\n")
