#!/usr/bin/env bash
set -euo pipefail
out="$PWD/build/integrity"
export LEAN_PATH="$PWD/build/rv32"
lean -s 131072 --run vsim/integrity/tools/Emit.lean > "$out/integrity.S"
arch=(-march=rv32imaf_zicsr_zifencei -mabi=ilp32f)
riscv32-esp-elf-gcc "${arch[@]}" -c "$out/integrity.S" -o "$out/integrity.o"
rm -f "$out/libvsimintegrity.a"
riscv32-esp-elf-ar rcsD "$out/libvsimintegrity.a" "$out/integrity.o"
riscv32-esp-elf-gcc "${arch[@]}" -nostdlib -nostartfiles \
  -Wl,--whole-archive "$out/libvsimintegrity.a" -Wl,--no-whole-archive \
  -Wl,-Ttext=0x10000 -Wl,-e,vsim_integrity_init -Wl,--no-relax -Wl,--build-id=none -o "$out/integrity.elf"
riscv32-esp-elf-nm -S --defined-only "$out/integrity.elf" | grep vsim_
