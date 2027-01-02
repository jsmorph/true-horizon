#!/usr/bin/env bash
# Same scenario code and input sequence using stock Horizon and VGC.
set -euo pipefail
cxx=${CXX:-g++}
out="$PWD/build/vgc"
mkdir -p "$out"/compare/{stock,vgc}
"$cxx" -std=c++17 -O1 -UNDEBUG -DVGC_STOCK_COMPARISON -I.. -I../tests/host \
  -I../firmware/libraries/PodLink/src -I../firmware/libraries/CabinV2/src vgc/sim/Demo.cpp -o "$out/compare/stock-panel"
cd build/core/vgc-demo
"$cxx" -std=c++17 -O1 -UNDEBUG -I. -I.. -I../../../../tests/host \
  -Ifirmware/libraries/PodLink/src -Ifirmware/libraries/CabinV2/src \
  -I../../../vgc/sim -I../../../vgc/include -I../../vgc \
  ../../../vgc/sim/Demo.cpp firmware/panel/Wamr.cpp -L.. -lwamr '-Wl,-rpath,$ORIGIN/../../core' \
  -o "$out/compare/vgc-panel"
# The executable is in build/vgc/compare, so its relative WAMR library is
# build/core. LD_LIBRARY_PATH is provided explicitly for this comparison.
LD_LIBRARY_PATH="$PWD/.." "$out/compare/vgc-panel" --compare "$out/compare/vgc" | tee "$out/compare/vgc.txt"
cd ../../../..
"$out/compare/stock-panel" --compare "$out/compare/stock" | tee "$out/compare/stock.txt"
python3 tools/screens.py "$out/compare/vgc" "$out/compare/vgc-png"
python3 tools/screens.py "$out/compare/stock" "$out/compare/stock-png"
cd verified
python3 -B vgc/sim/compare.py
