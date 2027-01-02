#!/usr/bin/env bash
set -euo pipefail
out=build/selection
riscv32-esp-elf-gcc -Wall -Wextra -Werror -Ivsim/selection -O2 -ffreestanding -std=c11 \
  -march=rv32imaf_zicsr_zifencei -mabi=ilp32f -nostdlib -nostartfiles \
  -ffunction-sections -Wl,-Ttext=0x10000 -Wl,-e,selection_caller -Wl,--no-relax \
  -Wl,--whole-archive vsim/selection/dist/libvsimselection.a -Wl,--no-whole-archive \
  vsim/selection/tests/caller.c -o "$out/caller.elf"
"${CXX:-g++}" -std=c++17 -O2 -I../tests/host -I../firmware/panel \
  -I../firmware/libraries/PodLink/src -I../firmware/libraries/CabinV2/src \
  vsim/selection/tests/horizon.cpp -o "$out/horizon"
"$out/horizon" > "$out/horizon.txt"
python3 -B vsim/selection/tests/oracle.py | tee "$out/test.log"
python3 -B vsim/selection/tests/handoff.py
