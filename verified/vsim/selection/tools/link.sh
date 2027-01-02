#!/usr/bin/env bash
set -euo pipefail
out="$PWD/build/selection"
export LEAN_PATH="$PWD/build/rv32"
lean -s 131072 --run vsim/selection/tools/Emit.lean > "$out/selection.S"
arch=(-march=rv32imaf_zicsr_zifencei -mabi=ilp32f)
riscv32-esp-elf-gcc "${arch[@]}" -c "$out/selection.S" -o "$out/selection.o"
rm -f "$out/libvsimselection.a"
riscv32-esp-elf-ar rcsD "$out/libvsimselection.a" "$out/selection.o"
riscv32-esp-elf-gcc "${arch[@]}" -nostdlib -nostartfiles \
  -Wl,--whole-archive "$out/libvsimselection.a" -Wl,--no-whole-archive \
  -Wl,-Ttext=0x10000 -Wl,-e,vsim_selection_init -Wl,--no-relax -Wl,--build-id=none -o "$out/selection.elf"
riscv32-esp-elf-nm -S --defined-only "$out/selection.elf" | grep vsim_
