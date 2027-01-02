#!/usr/bin/env bash
# Compile and check the standalone VGC core without the Horizon sketch/SDK.
# Run from verified/. No application binary or generated theorem is trusted.
set -euo pipefail
out="$PWD/build/rv32"
export LEAN_PATH="$out"
mkdir -p "$out/vgc/proof"
check() { lean -j2 -s 65536 -o "$out/$1.olean" "${2:-$1.lean}"; }
check rv32/Bytes
for name in Equations Rules Wind Costs Point FileCore Blocks Termination Scan ScanProof LoopFile More QuantProof Root Nearest TileProof Choice Latches Filters Scaling; do
  check "rv32/glide/$name"
done
check vgc/proof/Elf
