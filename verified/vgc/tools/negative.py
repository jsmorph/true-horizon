"""Reject one changed executable word in EACH released function."""
import os
import re
import struct
from pathlib import Path
from subprocess import run
from artifact import symbols, goals, require, ENTRIES

out = Path("build/vgc")
elf = out/"vgc.elf"
broken = out/"mutated.elf"
raw = bytearray(elf.read_bytes())
ph = struct.unpack_from("<I",raw,28)[0]
plen,pn = struct.unpack_from("<HH",raw,42)
segments = [struct.unpack_from("<8I",raw,ph+i*plen) for i in range(pn)]
for name,(a,data) in symbols(elf).items():
    # Flip a destination-register bit of the first instruction.
    fits=[off+a-addr for typ,off,addr,_,size,_,flags,_ in segments
          if typ==1 and flags&1 and addr<=a<addr+size]
    require(len(fits)==1, name)
    raw[fits[0]] ^= 0x80
broken.write_bytes(raw)
dst = Path("build/rv32/vgc/proof/Mutated.lean")
try:
    goals(broken,dst)
except ValueError as e:
    require("differs" in str(e), f"Unexpected validator failure: {e}")
else:
    raise RuntimeError("Byte validator accepted mutated code")
# Bypass the earlier byte guard specifically to exercise Lean's proof.
goals(broken,dst,compare=False)
env = {**os.environ, "VGC_ELF": str(broken.resolve())}
p = run(["lean","-j2","-s","65536",str(dst)],env=env,text=True,capture_output=True)
log = p.stdout+p.stderr
(out/"negative.log").write_text(log)
require(p.returncode != 0, "Kernel accepted mutated instructions")
# One failed proof per symbol, not merely an I/O or syntax failure.
for name in ENTRIES:
    form = "Stream.Integrity" if name in ("rayScan", "fieldScan", "bestScan") else "Exact"
    require(re.search(rf"Tactic `decide` proved that the proposition\n  {re.escape(form)} pc_{name} bytes_{name} [^\n]*\nis false", log),
            f"Missing failed byte identity proof for {name}")
    require(f"'VGC.{name}_file' depends on axioms: [sorryAx" in log or
            re.search(rf"'VGC\.{name}_file' depends on axioms: \[[^\n]*sorryAx",log),
            f"Missing kernel rejection for {name}")
print(f"Kernel rejected {len(ENTRIES)} mutated linked functions")
