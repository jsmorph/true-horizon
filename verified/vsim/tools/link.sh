#!/usr/bin/env bash
set -euo pipefail
out="$PWD/build/vsim"
export LEAN_PATH="$PWD/build/rv32"
lean -s 131072 --run vsim/tools/Emit.lean > "$out/vsim.S"
arch=(-march=rv32imaf_zicsr_zifencei -mabi=ilp32f)
riscv32-esp-elf-gcc "${arch[@]}" -c "$out/vsim.S" -o "$out/vsim.o"
rm -f "$out/libvsim.a"
riscv32-esp-elf-ar rcsD "$out/libvsim.a" "$out/vsim.o"
riscv32-esp-elf-gcc "${arch[@]}" -nostdlib -nostartfiles \
  -Wl,--whole-archive "$out/libvsim.a" -Wl,--no-whole-archive \
  -Wl,-Ttext=0x10000 -Wl,-e,vsim_init -Wl,--no-relax -Wl,--build-id=none -o "$out/vsim.elf"
riscv32-esp-elf-nm -S --defined-only "$out/vsim.elf" | grep vsim_
