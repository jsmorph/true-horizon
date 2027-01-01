#!/usr/bin/env bash
set -euo pipefail
lx=.lake/packages/leanexe
dir=$lx/x86
x86_path=$(lake -d "$dir" env printenv LEAN_PATH)
export LEAN_PATH="$LEAN_PATH:$PWD/build:$x86_path"
checked=$lx/tests/verified/checked-env.sh
if [[ ${1:-} == layout ]]; then
  "$checked" python3 -B runtime/link.py
  node runtime/probes.mjs x86
  exit
fi
mkdir -p build/x86
"$checked" lean -j1 --run "$dir/Compile.lean" build/better.wasm build/x86/better.o
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror "$dir/native.c" "$dir/invoke.c" \
  build/x86/better.o -o build/x86/better
mkdir -p build/runtime
"$checked" lean -j1 -s 65536 -o build/runtime/BetterObject.olean runtime/BetterObject.lean
"$checked" lean -j1 -s 262144 runtime/BetterX86.lean
test "$(build/x86/better betterDwell 1 4000 1000 2 0 0)" = '2 0 0'
test "$(build/x86/better betterDwell 2 4000 1000 2 0 0)" = '0 0 1'
test "$(build/x86/better betterDwell 1 4000 1000 1 1 0)" = '0 0 0'
