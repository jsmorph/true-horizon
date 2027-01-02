#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD/build/rv32"
out=build/vsim
lean -j2 -s 131072 -o "$LEAN_PATH/vsim/proof/Frame.olean" vsim/proof/Frame.lean | tee "$out/frame.log"
python3 -B - <<'PY'
from pathlib import Path
import re
roots=set()
for line in Path("build/vsim/frame.log").read_text().splitlines():
    match=re.fullmatch(r"'VSIM\.([^']+)' depends on axioms: \[(.+)\]",line)
    if not match or not set(match[2].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
        raise ValueError(line)
    roots.add(match[1])
if roots!={"Module.protectedInit","Module.protectedStep","no_unlock","silence"}:
    raise ValueError(roots)
PY
leanchecker --fresh -v vsim.proof.Frame | tee "$out/frame-fresh.txt"
