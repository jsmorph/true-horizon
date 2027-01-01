#!/usr/bin/env bash
set -euo pipefail
calls=build/core/calls.bin
trap 'rm -f "$calls"' EXIT
: > "$calls"
node runtime/vectors.mjs
build/core/replay "$calls"
: > "$calls"
node checks/chooser.mjs
node checks/chooser.mjs full
node checks/replay.mjs
bash checks/compare.sh dist "$@"
build/core/replay "$calls"
