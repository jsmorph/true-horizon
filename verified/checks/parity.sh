#!/usr/bin/env bash
set -euo pipefail
for mod in "$@"; do
    name=$(printf '%s' "$mod" | tr '[:upper:]' '[:lower:]')
    lean --run .lake/packages/leanexe/tools/Emit.lean "Horizon.${mod}Compiled" \
        "Horizon.$mod.compiled.module" "build/$name.wasm"
    lean -j1 -s 65536 "checks/$mod.lean"
    cmp "build/$name.wasm" "dist/$name.wasm"
    "${CXX:-c++}" -std=c++17 -O1 -I ../firmware/panel "checks/$mod.cpp" -o "build/$name"
    node "checks/$name.mjs"
done
