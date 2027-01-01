#!/usr/bin/env bash
# Prepare the exact leaf programs from which the assembler input is emitted.
set -euo pipefail
lx=${LEANEXE_DIR:-.lake/packages/leanexe}
revision=390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34
[[ $(git -C "$lx" rev-parse HEAD) == "$revision" ]]
[[ $(lean --version) == "Lean (version 4.36.0,"* ]]
out="$PWD/build/rv32"
export LEAN_PATH="$out"
mkdir -p "$out"/{LeanExe,rv32/glide}
for name in LeanExe/Base LeanExe/RV32/Machine; do
  git -C "$lx" show "$revision:$name.lean" | cmp - "$lx/$name.lean"
done
(cd "$lx" && lean -j2 -s 65536 -o "$out/LeanExe/Base.olean" LeanExe/Base.lean)
python3 -B rv32/glide/model.py "$lx"
for name in Machine Run Programs Stream Pipeline Quant Numerics Tiles Decision; do
  src="rv32/glide/$name.lean"
  if [[ $name == Machine ]]; then src="$out/$src"; fi
  lean -j2 -s 65536 -o "$out/rv32/glide/$name.olean" "$src"
done
lean -s 65536 --run rv32/glide/Emit.lean >"$out/Glide.S"
