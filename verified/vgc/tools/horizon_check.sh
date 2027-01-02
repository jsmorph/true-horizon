#!/usr/bin/env bash
# Complete archive-linked Horizon build and evidence. Run from verified/.
set -euo pipefail
export SCOPE=core VGC_HORIZON=1
out="$PWD/build/vgc"
mkdir -p "$out"
make SCOPE=core runtime-prepare
bash runtime/p4.sh glide
export LEAN_PATH="$PWD/build/rv32"
export VGC_ELF="$PWD/build/core/glide/p4/panel.ino.elf"
export VGC_APP="$PWD/build/core/glide/p4/panel.ino.bin"
make -C vgc verify-elf ELF="$VGC_ELF"
lean -j2 -s 65536 -o build/rv32/vgc/proof/App.olean vgc/proof/App.lean
lean -j2 -s 65536 -o build/rv32/rv32/glide/Sites.olean rv32/glide/Sites.lean
python3 -B vgc/tools/horizon_sites.py
lean -j2 -s 65536 -o build/rv32/vgc/proof/Horizon.olean build/rv32/vgc/proof/Horizon.lean
leanchecker --fresh -v vgc.proof.Horizon | tee "$out/horizon-fresh.txt"
cp build/core/glide/firmware/panel/Glide.h build/rv32/StagedGlide.h
"${CXX:-g++}" -std=c++17 -O2 -UNDEBUG -Wall -I../firmware/panel -Ibuild/core -pthread \
  -Iruntime -Ibuild/rv32 -Irv32/glide -Ivgc/include rv32/glide/Compare.cpp build/core/Wamr.o \
  -Lbuild/core -lwamr '-Wl,--gc-sections,-rpath,$ORIGIN' -o build/core/vgc-glide-replay
build/core/vgc-glide-replay >"$out/horizon-calls"
python3 -B vgc/tools/horizon_record.py filter
lean -s 65536 --run vgc/tests/Replay.lean <"$out/horizon-leaves" | tee "$out/horizon-replay.txt"
bash vgc/sim/build.sh
python3 -B vgc/tools/horizon_record.py record
