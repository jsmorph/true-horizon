"""Produce host ABI wrappers over the exact VGC instruction words in Horizon's ELF."""
import json
import re
import struct
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"tools"))
from artifact import symbols, digest, require, LOOPS, SCALARS

def generate(elf, output):
    image = symbols(elf)
    record = json.loads(Path("vgc/evidence.json").read_text())
    header = Path("vgc/include/vgc.h").read_text()
    source = ['// Generated from Horizon ELF. Never a replacement algorithm.',
              '#include "rv32.h"', '#include "vgc.h"', 'namespace vgcSim {']
    wrappers = []
    for n, (pc, data) in image.items():
        require(data.hex() == record["regions"]["glide_"+n]["little_endian"], n)
        kind, parameters = re.search(r"(uint(?:32|64)_t) glide_"+n+r"\(([^)]+)\);",header).groups()
        params = [s.strip() for s in parameters.split(",")]
        names = [re.search(r"(\w+)$",s).group() for s in params]
        pointer = n in LOOPS
        require(pointer == (len(names)==8 and "*" in params[-1]), n)
        scalar = n in SCALARS
        require(scalar == (kind=="uint32_t"), n)
        words = ",".join(hex(w) for w, in struct.iter_unpack("<I",data))
        source += [f"constexpr Word code_{n}[] = {{{words}}};"]
        args = names[:-1]+["0"] if pointer else names
        payload = ", "+names[-1]+", "+names[-2] if pointer else ""
        value = f"vgcSim::execute(vgcSim::routines[{len(wrappers)}], {{{','.join(args)}}}{payload})"
        wrappers.append(f'extern "C" {kind} glide_{n}({", ".join(params)}) {{ return {kind}({value}); }}')
    source += ["constexpr Routine routines[] = {"]
    for n,(pc,data) in image.items():
        arity=len(re.search(r" glide_"+n+r"\(([^)]+)\);",header).group(1).split(","))
        source += [f'  {{"{n}",{pc}u,code_{n},sizeof code_{n}/4,{str(n in SCALARS).lower()},{str(n in LOOPS).lower()},{arity}}},']
    source += ["};", f'constexpr char elfSha256[] = "{digest(Path(elf).read_bytes())}";',
               "}", *wrappers, ""]
    Path(output).write_text("\n".join(source))

if __name__=="__main__":
    generate(*sys.argv[1:])
