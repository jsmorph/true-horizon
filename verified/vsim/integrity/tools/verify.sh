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
out="$PWD/build/integrity"
export LEAN_PATH="$PWD/build/rv32"
mkdir -p "$out" "$LEAN_PATH"/{LeanExe,rv32/glide,vgc/proof,vsim/proof,vsim/integrity/proof}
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
python3 -B vsim/integrity/tools/emit.py
generated vsim/integrity/IntegrityInitRows
generated vsim/integrity/IntegrityStepRows
for m in Spec Clock History Compare Correct Native Trace Reasons Laws; do
  check "vsim/integrity/proof/$m"
done
bash vsim/integrity/tools/link.sh
cmp "$out/libvsimintegrity.a" vsim/integrity/dist/libvsimintegrity.a
export VGC_ELF="$out/integrity.elf"
before=$(sha256sum "$VGC_ELF" vsim/integrity/dist/*)
riscv32-esp-elf-objcopy -O ihex -j .text "$VGC_ELF" "$out/integrity.hex"
sed 's/\r$//' "$out/integrity.hex" | cmp - vsim/integrity/dist/integrity.hex
python3 -B vsim/integrity/tools/artifact.py "$VGC_ELF"
generated vsim/integrity/Linked
export VGC_ELF="$out/mutated.elf"
generated vsim/integrity/Negative
check vsim/integrity/proof/Audit | tee "$out/Audit.log"
leanchecker --fresh -v vsim.integrity.proof.Audit | tee "$out/fresh.txt"
bash vsim/integrity/tests/run.sh
[[ $(sha256sum "$out/integrity.elf" vsim/integrity/dist/*) == "$before" ]]
python3 -B vsim/integrity/tools/record.py
cmp "$out/evidence.json" vsim/integrity/evidence.json
