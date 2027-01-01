"""A matching ELF and app with a changed deadline must fail the Lean file theorem."""
from pathlib import Path
from struct import pack
from subprocess import run, PIPE, STDOUT
from tempfile import TemporaryDirectory

from link import app, image, require


_, _, _, code = image()
original = pack("<66I", *code)
# Change ADDI ra, ra, 904 after LUI ra, 1. The new threshold is 5001 ms.
changed = bytearray(original)
require(code[13+25] == 0x38808093, "review deadline")
changed[4*(13+25)+2] ^= 0x10
with TemporaryDirectory(dir="build/rv32") as tmp:
    copies = Path(tmp) / app
    copies.mkdir(parents=True)
    for ext in ("elf", "bin"):
        path = app / ("panel.ino." + ext)
        data = path.read_bytes()
        require(data.count(original) == 1, "expected unique linked block")
        (copies / path.name).write_bytes(data.replace(original, changed))

    # Re-run only the kernel check. Both copies agree, and no digest or
    # packaging check can reject the mutation before the theorem does.
    result = run(["lean", "-j2", "-s", "65536", str(Path("rv32/Image.lean").resolve())],
                 cwd=tmp, stdout=PIPE, stderr=STDOUT, text=True)
    require(result.returncode != 0 and "decide" in result.stdout and
            "unpack appBytes" in result.stdout, result.stdout[:1200])
    print("Lean rejected the matching 5001 ms copies")
