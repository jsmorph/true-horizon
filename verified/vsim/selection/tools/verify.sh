#!/usr/bin/env bash
# From verified/. No previously compiled objects are proof inputs.
set -euo pipefail
lx=${LEANEXE_DIR:-.lake/packages/leanexe}
revision=390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34
[[ $(git -C "$lx" rev-parse HEAD) == "$revision" ]]
[[ $(lean --version) == "Lean (version 4.36.0,"* ]]
[[ $(riscv32-esp-elf-gcc --version) == *esp-14.2.0_20250730* ]]
[[ $(riscv32-esp-elf-as --version) == *2.43.1* ]]
for m in LeanExe/Base LeanExe/RV32/Machine; do
  git -C "$lx" show "$revision:$m.lean" | cmp - "$lx/$m.lean"
done
out="$PWD/build/selection"
export LEAN_PATH="$PWD/build/rv32"
mkdir -p "$out" "$LEAN_PATH"/{LeanExe,rv32/glide,vgc/proof,vsim/proof,vsim/selection/proof}
rm -f "$out"/{fresh.txt,tests.json,evidence.json}
check() {
  echo "Checking $1"
  lean -j2 -s 262144 -o "$LEAN_PATH/$1.olean" "${2:-$1.lean}"
}
generated() { check "$1" "$LEAN_PATH/$1.lean"; }
(cd "$lx" && check LeanExe/Base)
python3 -B rv32/glide/model.py "$lx"
generated rv32/glide/Machine
for m in rv32/glide/Run rv32/Bytes vgc/proof/Elf vsim/proof/Machine vsim/proof/Logic; do
  check "$m"
done
check vsim/selection/proof/Spec
# Independent circuits share only the checked machine and logic above.
(
  source vsim/selection/tools/gate.sh
  check vsim/selection/proof/Gate
) &
gate_pid=$!
python3 -B vsim/selection/tools/emit.py
generated vsim/selection/SelectionInitRows
generated vsim/selection/SelectionStepRows
for m in Bounds Correct Native Decision Dwell History Reasons; do
  check "vsim/selection/proof/$m"
done
bash vsim/selection/tools/link.sh
cmp "$out/libvsimselection.a" vsim/selection/dist/libvsimselection.a
export VGC_ELF="$out/selection.elf"
riscv32-esp-elf-objcopy -O ihex -j .text "$VGC_ELF" "$out/selection.hex"
sed 's/\r$//' "$out/selection.hex" | cmp - vsim/selection/dist/selection.hex
python3 -B vsim/selection/tools/artifact.py "$VGC_ELF"
generated vsim/selection/Linked
export VGC_ELF="$out/mutated.elf"
generated vsim/selection/Negative
wait "$gate_pid"
before=$(sha256sum "$out/selection.elf" build/vsim/vsim.elf vsim/selection/dist/*)
check vsim/selection/proof/Wiring
check vsim/selection/proof/Audit | tee "$out/Audit.log"
leanchecker --fresh -v vsim.selection.proof.Audit | tee "$out/fresh.txt"
bash vsim/selection/tests/run.sh
[[ $(sha256sum "$out/selection.elf" build/vsim/vsim.elf vsim/selection/dist/*) == "$before" ]]
python3 -B vsim/selection/tools/record.py
cmp "$out/evidence.json" vsim/selection/evidence.json
