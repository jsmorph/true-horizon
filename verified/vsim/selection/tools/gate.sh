#!/usr/bin/env bash
# Source from verify.sh. Rebuild the gate and its native use theorem.
mkdir -p "$PWD/build/vsim"
check vsim/proof/Spec
python3 -B vsim/tools/emit.py
generated vsim/proof/InitRows
generated vsim/proof/GateRows
for m in Correct History Release Trace; do check "vsim/proof/$m"; done
bash vsim/tools/link.sh
cmp build/vsim/libvsim.a vsim/dist/libvsim.a
export VGC_ELF="$PWD/build/vsim/vsim.elf"
python3 -B vsim/tools/image.py "$VGC_ELF" Linked
generated vsim/proof/Linked
