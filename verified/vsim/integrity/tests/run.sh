#!/usr/bin/env bash
set -euo pipefail
out=build/integrity
riscv32-esp-elf-gcc -Wall -Wextra -Werror -Ivsim/integrity -O2 -std=c11 \
  -march=rv32imaf_zicsr_zifencei -mabi=ilp32f -nostdlib -nostartfiles \
  -ffunction-sections -Wl,-Ttext=0x10000 -Wl,-e,integrity_caller -Wl,--no-relax \
  -Wl,--whole-archive vsim/integrity/dist/libvsimintegrity.a -Wl,--no-whole-archive \
  vsim/integrity/tests/caller.c -o "$out/caller.elf"
"${CXX:-g++}" -std=c++17 -O2 -I../tests/host -I../firmware/panel \
  vsim/integrity/tests/horizon.cpp -o "$out/horizon"
"$out/horizon" > "$out/horizon.txt"
python3 -B vsim/integrity/tests/oracle.py | tee "$out/test.log"
riscv32-esp-elf-gcc -march=rv32imaf_zicsr_zifencei -mabi=ilp32f -nostdlib -nostartfiles \
  -Wl,--whole-archive vsim/dist/libvsim.a -Wl,--no-whole-archive \
  -Wl,-Ttext=0x10000 -Wl,-e,vsim_init -Wl,--no-relax -Wl,--build-id=none -o "$out/gate.elf"
python3 -B vsim/integrity/tests/handoff.py
