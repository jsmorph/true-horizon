#!/usr/bin/env bash
set -euo pipefail
out=build/pair
riscv32-esp-elf-gcc -Wall -Wextra -Werror -Ivsim/pair \
  -march=rv32imaf_zicsr_zifencei -mabi=ilp32f -std=c11 -xc -c -o "$out/cabi.o" - <<'C'
#include "vsim_pair.h"
_Static_assert(sizeof(VsimPair) == 1744, "pair ABI size");
_Static_assert(_Alignof(VsimPair) == 4 && VP_ABI == 1, "pair ABI alignment and version");
_Static_assert(VP_MASK == 0 && VP_REASON == 1 && VP_RECEIVER == 2 && VP_BOOT == 3 &&
               VP_HAVE_HIGH == 4 && VP_HIGH_WEEK == 5 && VP_HIGH_TOW == 6 &&
               VP_HIGH_TIME == 7 && VP_HAVE_MARK == 9 && VP_WATERMARK == 10 &&
               VP_A == 12 && VP_B == 24 && VP_LOCKED == 36, "state");
_Static_assert(VP_RX_IN == 37 && VP_BOOT_IN == 38 && VP_KIND == 39 &&
               VP_WEEK_IN == 40 && VP_TOW_IN == 41 && VP_TIME_IN == 42 &&
               VP_VALID == 44 && VP_ID == 45 && VP_SCRATCH == 46, "event");
_Static_assert(VP_LIVE == 0 && VP_WEEK == 1 && VP_TOW == 2 && VP_MEASURED == 3 &&
               VP_HAS_PVT == 5 && VP_PVT_ID == 6 && VP_HAS_COV == 7 && VP_COV_ID == 8 &&
               VP_BAD == 9 && VP_CLOSED == 10 && VP_DELIVER == 11, "slot");
_Static_assert(VP_OPEN == 1 && VP_PVT == 2 && VP_COV == 3 && VP_THROUGH == 4, "events");
_Static_assert(VP_ALLOW_A == 1 && VP_ALLOW_B == 2, "return bits");
_Static_assert(VP_LOCK == 1 && VP_FULL == 2 && VP_ORDER == 4 && VP_REGRESSION == 8 &&
               VP_BREACH == 16 && VP_UNSCHEDULED == 32 && VP_IGNORED == 64 &&
               VP_FOREIGN == 128 && VP_METADATA == 256, "reasons");
uint32_t (*const call[])(VsimPair*) = {vsim_pair_init, vsim_pair_step};
C
riscv32-esp-elf-gcc -Wall -Wextra -Werror -Ivsim/pair -O2 -std=c11 \
  -march=rv32imaf_zicsr_zifencei -mabi=ilp32f -nostdlib -nostartfiles \
  -ffunction-sections -Wl,-Ttext=0x10000 -Wl,-e,pair_caller -Wl,--no-relax \
  -Wl,--whole-archive vsim/pair/dist/libvsimpair.a -Wl,--no-whole-archive \
  vsim/pair/tests/caller.c -o "$out/caller.elf"
node vsim/pair/tests/reference.mjs "$1" >"$out/scheduler.json"
python3 -B vsim/pair/tests/oracle.py | tee "$out/test.log"
