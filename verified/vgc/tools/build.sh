#!/usr/bin/env bash
# Emit and link the release inventory, not the Horizon application.
# Use Espressif's RV32 compiler (14.2.0_20250730 recorded baseline).
set -euo pipefail
prefix=${VGC_CROSS_PREFIX:-riscv32-esp-elf-}
out="$PWD/build/vgc"
mkdir -p "$out" "$PWD/build/rv32/vgc/proof"
bash rv32/glide/emit.sh
python3 -B vgc/tools/artifact.py prepare
arch=(-march=rv32imaf_zicsr_zifencei -mabi=ilp32f)
"${prefix}gcc" "${arch[@]}" -c "$out/VGC.S" -o "$out/vgc.o"
rm -f "$out/libvgc.a"
"${prefix}ar" rcsD "$out/libvgc.a" "$out/vgc.o"
"${prefix}gcc" "${arch[@]}" -nostdlib -nostartfiles \
  -Wl,--whole-archive "$out/libvgc.a" -Wl,--no-whole-archive \
  -Wl,-Ttext=0x10000 -Wl,-e,glide_project -Wl,--no-relax -Wl,--build-id=none -o "$out/vgc.elf"
# The ELF is a link/proof fixture, not a bootable application.
"${prefix}gcc" --version | sed -n '1p' | tee "$out/compiler.txt"
python3 -B vgc/tools/artifact.py goals "$out/vgc.elf" "$PWD/build/rv32/vgc/proof/Linked.lean"
