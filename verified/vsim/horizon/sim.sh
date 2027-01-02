#!/usr/bin/env bash
set -euo pipefail
out=build/vsim
app=$out/horizon/p4/panel.ino.elf
python3 -B vsim/horizon/stage.py sim
python3 -B vsim/horizon/flight.py
python3 -B vgc/sim/generate.py "$app" "$out/VgcImage.h"
python3 -B vsim/tools/image.py "$app" Emulated app
g++ -std=c++17 -O1 -UNDEBUG -w -I. -I"$out" -Ibuild/core -I../tests -I../tests/host \
  -I"$out/sim/firmware/libraries/PodLink/src" -I"$out/sim/firmware/libraries/CabinV2/src" \
  -Ivgc/sim -Ivgc/include -Ivsim/include \
  "$out/sim/tests/Flights.cpp" "$out/sim/firmware/panel/Wamr.cpp" \
  -Lbuild/core -lwamr -Wl,-rpath,"$PWD/build/core" -o "$out/Flights"
"$out/Flights" ../web/data/terrain.bin - - only=flt-gps-high >"$out/flight.log" 2>&1
python3 -B vsim/horizon/report.py
