#!/usr/bin/env bash
set -euo pipefail
lean --run .lake/packages/leanexe/tools/Emit.lean Horizon.ChooserCompiled \
  Horizon.Airport.compiled.module build/chooser.wasm
lean -j1 -s 65536 checks/Chooser.lean
