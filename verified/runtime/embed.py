"""Only the reviewed chooser may be linked. The loader works on a private copy."""
from hashlib import sha256
from pathlib import Path
from sys import argv

data = Path("dist/chooser.wasm").read_bytes()
if sha256(data).hexdigest() != "ed478a6e212aa81d22d6423a76b3c01c1b4dfc46c9f48602f39dc5845e62f9f0":
    raise SystemExit("Unexpected chooser bytes. Recheck the proofs and review the pin.")
if len(argv) > 1:
    image, = argv[1:]
    if Path(image).read_bytes().count(data) != 1:
        raise SystemExit(f"Expected one intact chooser in {image}")
    print(f"Found the exact {len(data)} chooser bytes in {image}")
    raise SystemExit(0)

with Path("build/runtime/ChooserBytes.h").open("w") as header:
    print("#pragma once", file=header)
    print("static const unsigned char chooserBytes[] = {", file=header)
    for offset in range(0, len(data), 16):
        print("  " + ", ".join(map(str, data[offset:offset+16])) + ",", file=header)
    print("};", file=header)
