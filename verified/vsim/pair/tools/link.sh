#!/usr/bin/env bash
set -euo pipefail
out="$PWD/build/pair"
export LEAN_PATH="$PWD/build/rv32"
lean -s 131072 --run vsim/pair/tools/Emit.lean > "$out/pair.S"
arch=(-march=rv32imaf_zicsr_zifencei -mabi=ilp32f)
riscv32-esp-elf-gcc "${arch[@]}" -c "$out/pair.S" -o "$out/pair.o"
rm -f "$out/libvsimpair.a"
riscv32-esp-elf-ar rcsD "$out/libvsimpair.a" "$out/pair.o"
riscv32-esp-elf-gcc "${arch[@]}" -nostdlib -nostartfiles \
  -Wl,--whole-archive "$out/libvsimpair.a" -Wl,--no-whole-archive \
  -Wl,-Ttext=0x10000 -Wl,-e,vsim_pair_init -Wl,--no-relax -Wl,--build-id=none -o "$out/pair.elf"
riscv32-esp-elf-nm -S --defined-only "$out/pair.elf" | grep vsim_
