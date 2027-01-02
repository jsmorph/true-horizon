#!/usr/bin/env bash
# Build and test the desktop renderer against the final Horizon ELF.
# From verified/. The P4 build and host WAMR assets must already exist.
set -euo pipefail
out=build/vgc
elf=build/core/glide/p4/panel.ino.elf
python3 -B vgc/tools/horizon_image.py image
python3 -B vgc/sim/generate.py "$elf" "$out/VgcImage.h"
python3 -B vgc/tests/reference.py >"$out/cases"
cxx=${CXX:-g++}
"$cxx" -std=c++17 -O2 -Wall -Wextra -Werror -Ivgc/sim -Ivgc/include -I"$out" vgc/sim/replay.cpp -o "$out/sim-replay"
"$out/sim-replay" <"$out/cases" | tee "$out/sim-replay.txt"
"$out/sim-replay" <"$out/horizon-leaves" | tee "$out/sim-horizon-replay.txt"
VGC_HORIZON=1 VGC_SIM=1 SCOPE=core python3 -B runtime/stage.py glide
cd build/core/vgc-demo
"$cxx" -std=c++17 -O1 -UNDEBUG -I. -I.. -I../../../../tests/host \
  -Ifirmware/libraries/PodLink/src -Ifirmware/libraries/CabinV2/src \
  -I../../../vgc/sim -I../../../vgc/include -I../../vgc \
  ../../../vgc/sim/Demo.cpp firmware/panel/Wamr.cpp -L.. -lwamr '-Wl,-rpath,$ORIGIN/..' -o vgc-demo
mkdir -p screens
./vgc-demo --scripted screens | tee ../../vgc/demo.txt
python3 ../../../../tools/screens.py screens png
cd ../../..
python3 -B vgc/sim/smoke.py | tee build/vgc/demo-http.txt
