#!/usr/bin/env bash
set -euo pipefail
mkdir -p build/checks
final=0
for mod in "$@"; do
    name=$(printf '%s' "$mod" | tr '[:upper:]' '[:lower:]')
    lean --run .lake/packages/leanexe/tools/Emit.lean "Horizon.${mod}Compiled" \
        "Horizon.$mod.compiled.module" "build/$name.wasm"
    case "$mod" in
        Track|Curve|Descent)
            lean -j1 -s 65536 -o "build/checks/$mod.olean" "checks/$mod.lean"
            final=$((final+1)) ;;
        *) lean -j1 -s 65536 "checks/$mod.lean" ;;
    esac
    cmp "build/$name.wasm" "dist/$name.wasm"
done
if [[ $final == 3 ]]; then
    LEAN_PATH="$LEAN_PATH:$PWD/build" lean -j1 -s 65536 checks/FinalPath.lean
fi
bash checks/compare.sh build "$@"
