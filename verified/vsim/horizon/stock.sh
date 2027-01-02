#!/usr/bin/env bash
set -euo pipefail
out=build/vsim
python3 -B vsim/horizon/stock.py
g++ -std=c++17 -O0 -UNDEBUG -w -I../tests -I../tests/host \
 -I../firmware/libraries/PodLink/src -I../firmware/libraries/CabinV2/src \
 "$out/Stock.cpp" -o "$out/Stock"
"$out/Stock" ../web/data/terrain.bin - - only=flt-gps-high >"$out/stock.log" 2>&1
grep -c '^FLIP' "$out/stock.log"
