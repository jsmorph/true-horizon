#!/usr/bin/env bash
# From verified/. No previously compiled objects are proof inputs.
set -euo pipefail
lx=${LEANEXE_DIR:-.lake/packages/leanexe}
imu=${IMU_DIR:-../../imu}
revision=390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34
[[ $(git -C "$lx" rev-parse HEAD) == "$revision" ]]
[[ $(lean --version) == "Lean (version 4.36.0,"* ]]
[[ $(riscv32-esp-elf-gcc --version) == *esp-14.2.0_20250730* ]]
[[ $(riscv32-esp-elf-as --version) == *2.43.1* ]]
for m in LeanExe/Base LeanExe/RV32/Machine; do
  git -C "$lx" show "$revision:$m.lean" | cmp - "$lx/$m.lean"
done
out="$PWD/build/pair"
export LEAN_PATH="$PWD/build/rv32"
mkdir -p "$out" "$LEAN_PATH"/{LeanExe,Imu,rv32/glide,vgc/proof,vsim/proof,vsim/pair/proof}
rm -f "$out"/{fresh.txt,tests.json,evidence.json}
check() {
  echo "Checking $1"
  lean -j2 -s 262144 -o "$LEAN_PATH/$1.olean" "${2:-$1.lean}"
}
generated() { check "$1" "$LEAN_PATH/$1.lean"; }
python3 -B vsim/pair/tools/reference.py "$imu"
generated Imu/Deadline
(cd "$lx" && check LeanExe/Base)
python3 -B rv32/glide/model.py "$lx"
generated rv32/glide/Machine
for m in rv32/glide/Run rv32/Bytes vgc/proof/Elf vsim/proof/Machine vsim/proof/Logic; do
  check "$m"
done
python3 -B vsim/pair/tools/emit.py
generated vsim/pair/PairInitRows
generated vsim/pair/PairStepRows
for m in Spec Reference State History Invariant Correct Native Decisions Stream Lifetime; do
  check "vsim/pair/proof/$m"
done
bash vsim/pair/tools/link.sh
cmp "$out/libvsimpair.a" vsim/pair/dist/libvsimpair.a
export VGC_ELF="$out/pair.elf"
before=$(sha256sum "$VGC_ELF" vsim/pair/dist/*)
riscv32-esp-elf-objcopy -O ihex -j .text "$VGC_ELF" "$out/pair.hex"
sed 's/\r$//' "$out/pair.hex" | cmp - vsim/pair/dist/pair.hex
python3 -B vsim/pair/tools/artifact.py "$VGC_ELF"
generated vsim/pair/Linked
export VGC_ELF="$out/mutated.elf"
generated vsim/pair/Negative
check vsim/pair/proof/Audit | tee "$out/Audit.log"
bash vsim/pair/tests/run.sh "$imu"
leanchecker --fresh -v vsim.pair.proof.Audit | tee "$out/fresh.txt"
[[ $(sha256sum "$out/pair.elf" vsim/pair/dist/*) == "$before" ]]
python3 -B vsim/pair/tools/record.py
cmp "$out/evidence.json" vsim/pair/evidence.json
