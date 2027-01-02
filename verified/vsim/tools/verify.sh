#!/usr/bin/env bash
# Run in verified/. Regenerate all proof dependencies from source.
set -euo pipefail
mode=${1:-standalone}
[[ $mode == standalone || $mode == horizon ]]
lx=${LEANEXE_DIR:-.lake/packages/leanexe}
rev=390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34
[[ $(git -C "$lx" rev-parse HEAD) == "$rev" ]]
[[ $(lean --version) == "Lean (version 4.36.0,"* ]]
[[ $(riscv32-esp-elf-gcc --version) == *esp-14.2.0_20250730* ]]
[[ $(riscv32-esp-elf-as --version) == *2.43.1* ]]
for module in LeanExe/Base LeanExe/RV32/Machine; do
  git -C "$lx" show "$rev:$module.lean" | cmp - "$lx/$module.lean"
done
export LEAN_PATH="$PWD/build/rv32"
out="$PWD/build/vsim"
mkdir -p "$out" "$LEAN_PATH"/{LeanExe,rv32/glide,vgc/proof,vsim/proof}
check() { lean -j2 -s 262144 -o "$LEAN_PATH/$1.olean" "${2:-$1.lean}"; }
generated() { check "vsim/proof/$1" "$LEAN_PATH/vsim/proof/$1.lean"; }
(cd "$lx" && check LeanExe/Base)
python3 -B rv32/glide/model.py "$lx"
check rv32/glide/Machine "$LEAN_PATH/rv32/glide/Machine.lean"
check rv32/glide/Run
check rv32/Bytes
check vgc/proof/Elf
for module in Machine Logic Spec; do check "vsim/proof/$module"; done
python3 -B vsim/tools/emit.py
generated InitRows
generated GateRows
for module in Correct History Release Trace; do check "vsim/proof/$module"; done
bash vsim/tools/link.sh
cmp "$out/libvsim.a" vsim/dist/libvsim.a
export VGC_ELF="$out/vsim.elf"
before=$(sha256sum "$VGC_ELF" vsim/dist/libvsim.a)
python3 -B vsim/tools/image.py "$VGC_ELF" Linked
generated Linked
python3 -B vsim/tools/negative.py
export VGC_ELF="$out/mutated.elf"
generated Negative
check vsim/proof/Audit
bash vsim/tools/frame.sh
riscv32-esp-elf-gcc -std=c11 -Wall -Wextra -Werror -Ivsim/include -march=rv32imaf_zicsr_zifencei \
  -mabi=ilp32f -xc -c -o "$out/cabi.o" - <<'C'
#include "vsim.h"
_Static_assert(sizeof(Vsim)==1432, "context");
_Static_assert(sizeof(VsimReceipt)==28, "receipt");
C
python3 -B vsim/tests/oracle.py | tee "$out/oracle.log"
g++ -std=c++17 -Wall -Wextra -Werror -UNDEBUG -Ivsim/include -I"$out" -Ivsim/horizon \
  vsim/tests/adapter.cpp -o "$out/adapter"
"$out/adapter"
rm -f "$out/fresh.txt"
root=Audit
if [[ $mode == horizon ]]; then
  make SCOPE=core runtime-prepare
  bash rv32/glide/emit.sh
  bash vgc/tools/prove.sh
  check vgc/proof/App
  check rv32/glide/Sites
  bash vsim/horizon/build.sh
  bash vsim/horizon/check.sh
  check vsim/proof/Combined
  root=Combined
  bash vsim/horizon/stock.sh
  bash vsim/horizon/sim.sh
fi
leanchecker --fresh -v "vsim.proof.$root" | tee "$out/fresh.txt"
[[ $(sha256sum "$out/vsim.elf" vsim/dist/libvsim.a) == "$before" ]]
python3 -B vsim/tools/record.py "$mode"
