#!/usr/bin/env bash
# Rebind the released leaf proofs to the actual combined benchmark ELF.
# The checked subset is the exact retained symbol inventory.
set -euo pipefail
cd "$(dirname "$0")/../.."
out="$PWD/build/rv32"
export LEAN_PATH="$out"
export VGC_ELF="$PWD/build/vgc/bench/vgc-all.elf"
before=$(sha256sum "$VGC_ELF")
python3 -B - <<'PY'
import json,sys
from pathlib import Path
sys.path.insert(0,"vgc/tools")
import artifact
x=json.loads(Path("build/vgc/bench/measurements.json").read_text())
expected=set(x["size"]["vgc-all"]["vgc_leaf_symbols"])
assert expected and len(expected)<29
import hashlib
assert hashlib.sha256(Path("build/vgc/bench/vgc-all.elf").read_bytes()).hexdigest()==x["size"]["vgc-all"]["elf_sha256"]
artifact.goals("build/vgc/bench/vgc-all.elf","build/rv32/vgc/proof/Benchmark.lean",expected=expected)
print("Exact benchmark leaf entries:",len(expected))
PY
lean -j2 -s 65536 -o "$out/vgc/proof/Benchmark.olean" "$out/vgc/proof/Benchmark.lean" | tee build/vgc/bench/proof.log
leanchecker --fresh -v vgc.proof.Benchmark | tee build/vgc/bench/fresh.log
[[ $(sha256sum "$VGC_ELF") == "$before" ]]
python3 -B vgc/bench/record.py
