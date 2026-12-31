#!/usr/bin/env bash
set -euo pipefail
dir=$1
shift
mkdir -p build
for mod in "$@"; do
    name=$(printf '%s' "$mod" | tr '[:upper:]' '[:lower:]')
    "${CXX:-c++}" -std=c++17 -O1 -I ../firmware/panel -I ../tests/host \
        "checks/$mod.cpp" -o "build/$name"
    node "checks/$name.mjs" "$dir"
done
