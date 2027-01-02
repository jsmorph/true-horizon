#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
# Use the exact staged header from the integration generator. No WAMR is linked.
test -f build/core/glide/firmware/panel/Glide.h || { echo 'Generate the staged sources: VGC_HORIZON=1 SCOPE=core python3 runtime/stage.py glide' >&2; exit 1; }
out=build/vgc/bench
mkdir -p "$out"
tool=${RV32_PREFIX:-riscv32-esp-elf-}
cxx="${tool}g++"
flags=(-march=rv32imafc_zicsr_zifencei_xesppie -mabi=ilp32f -mno-relax)
# Same compiler, ISA, size optimization and section policy. Deliberately no
# startup/RTOS, stack protector, LTO or ESP-specific ROM symbol redirections.
for b in stock vgc; do
 if [ "$b" = stock ]; then inc=../firmware/panel; v=0; else inc=build/core/glide/firmware/panel; v=1; fi
 "$cxx" -c -Os -std=gnu++2a "${flags[@]}" -ffunction-sections -fdata-sections -fno-exceptions -fno-rtti -DVGC=$v -I"$inc" -Ivgc/include -Irv32/glide -Iruntime vgc/bench/Paths.cpp -o "$out/$b.o"
 inputs=("$out/$b.o")
 if [ "$b" = vgc ]; then
   "${tool}gcc" -c "${flags[@]}" rv32/glide/Transfer.S -o "$out/transfer.o"
   inputs+=("$out/transfer.o" vgc/dist/libvgc.a)
 fi
 for op in flight arrival field ray choose all; do
   if [ "$op" = all ]; then
     keep=(-Wl,-u,bench_flight,-u,bench_arrival,-u,bench_field,-u,bench_ray,-u,bench_choose,-u,bench_layout)
     entry=bench_arrival
   elif [ "$op" = choose ]; then keep=(-Wl,-u,bench_layout); entry=bench_choose
   else keep=(); entry=bench_$op; fi
   "$cxx" -nostdlib "${flags[@]}" -Wl,--no-relax,--gc-sections,-e,"$entry",-T,vgc/bench/bench.ld "${keep[@]}" -o "$out/$b-$op.elf" "${inputs[@]}" -lm -lc -lgcc
 done
done
"$cxx" --version > "$out/compiler.txt"
# Host cross-check uses the pre-existing independent VGC interpreter and
# exact release fixture (generate from the archived linked library image).
python3 -B vgc/sim/generate.py build/vgc/vgc.elf "$out/VgcImage.h"
for b in stock vgc; do
 if [ "$b" = stock ]; then inc=../firmware/panel; v=0; else inc=build/core/glide/firmware/panel; v=1; fi
 "${CXX:-g++}" -std=c++17 -O2 -DVGC=$v -I"$inc" -Ivgc/include -Irv32/glide -Iruntime -I"$out" -Ivgc/sim vgc/bench/Host.cpp -o "$out/host-$b"
done
python3 -B vgc/bench/measure.py
