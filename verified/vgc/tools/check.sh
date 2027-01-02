#!/usr/bin/env bash
# Check the reference linked image, or the given final RV32 executable.
# External callers use the same proof, instantiated at their actual addresses.
set -euo pipefail
out="$PWD/build/rv32"
export LEAN_PATH="$out"
export VGC_ELF="$(realpath "${1:-build/vgc/vgc.elf}")"
bash vgc/tools/prove.sh
python3 -B vgc/tools/artifact.py goals "$VGC_ELF" "$out/vgc/proof/Linked.lean"
mkdir -p build/vgc
before=$(sha256sum "$VGC_ELF")
lean -j2 -s 65536 -o "$out/vgc/proof/Linked.olean" "$out/vgc/proof/Linked.lean" | tee build/vgc/proof.txt
leanchecker --fresh -v vgc.proof.Linked | tee build/vgc/fresh.txt
[[ $(sha256sum "$VGC_ELF") == "$before" ]]
if [[ $# == 0 ]]; then
  python3 -B vgc/tests/reference.py >build/vgc/cases
  lean -s 65536 --run vgc/tests/Replay.lean <build/vgc/cases | tee build/vgc/replay.txt
  python3 -B vgc/tools/negative.py | tee build/vgc/negative.txt
  python3 -B vgc/tools/record.py
fi
