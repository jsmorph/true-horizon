#!/usr/bin/env bash
set -euo pipefail
dir=$1
shift
mkdir -p build
for mod in "$@"; do
    name=$(printf '%s' "$mod" | tr '[:upper:]' '[:lower:]')
    if [[ $mod == Range ]]; then
        sed -n '/^inline float roughNm(/,/^\/\/ ---- Search/p' \
            ../firmware/panel/Navigation.h > build/NearestFixture.h
    fi
    if [[ $mod == Sampling ]]; then
        # Isolate the panel functions from the display and storage dependencies.
        sed -n -e '/^inline float metres(int16_t /,/^}/p' \
            -e '/^inline float storeHeight(int /,/^}/p' \
            -e '/^inline float storeHighest(int /,/^}/p' \
            ../firmware/panel/Terrain.h > build/TerrainFixture.h
    fi
    "${CXX:-c++}" -std=c++17 -O1 -I ../firmware/panel -I ../tests/host \
        "checks/$mod.cpp" -o "build/$name"
    node "checks/$name.mjs" "$dir"
done
