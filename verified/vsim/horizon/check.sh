#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD/build/rv32"
export VGC_ELF="$PWD/build/vsim/horizon/p4/panel.ino.elf"
export VGC_APP="${VGC_ELF%.elf}.bin"
before=$(sha256sum "$VGC_ELF" "$VGC_APP")
python3 -B vsim/horizon/goals.py
for name in Horizon Vgc Calls; do
  f="$LEAN_PATH/vsim/proof/$name"
  lean -j2 -s 262144 -o "$f.olean" "$f.lean"
done
[[ $(sha256sum "$VGC_ELF" "$VGC_APP") == "$before" ]]
