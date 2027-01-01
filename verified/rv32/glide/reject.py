"""Change one destination in each routine in BOTH inputs and test the Lean predicates."""
from pathlib import Path
from runpy import run_path
from subprocess import run
from tempfile import TemporaryDirectory


link = run_path("rv32/link.py")
app, blocks = link["app"], {}
link["image"](blocks)
link["require"](len(blocks) == len(link["leaves"]), "expected the glide build")
with TemporaryDirectory(dir="build/rv32") as tmp:
    out = Path(tmp) / app
    out.mkdir(parents=True)
    src = ["import rv32.glide.More", "import rv32.glide.TileProof","import rv32.glide.Scaling", "open GlideRV", "set_option maxRecDepth 50000",
           "set_option maxHeartbeats 6000000"]
    # The first instruction is a real RV32 arithmetic instruction or LUI.
    # Toggle bit 7 (rd), keeping the opcode intact and the two files equal.
    for ext in ("elf", "bin"):
        path = app / ("panel.ino." + ext)
        buf = path.read_bytes()
        for addr, code in blocks.values():
            link["require"](buf.count(code) == 1, f"ambiguous block at {addr}")
            buf = buf.replace(code, bytes([code[0] ^ 128]) + code[1:])
        (out / path.name).write_bytes(buf)
    for name, (addr, code) in blocks.items():
        if name.endswith("Scan"):
            symbol = "bestScan" if name == "bestScan" else "Stream."+name
            check = f"¬ Stream.Integrity {addr} bad_{name} {symbol} ∧ " \
                    f"¬ Stream.Layout (fetch {addr} bad_{name}) {addr} {symbol}"
        else:
            check = f"¬ Exact {addr} bad_{name} {name} ∧ " \
                    f"installed (fetch {addr} bad_{name}) {addr} {name} = false"
        src.append(f"""
def bad_{name} := glideApp% {addr} {len(code)}
example : bad_{name} = glideElf% {addr} {len(code)} ∧
    {check} := by decide +kernel
""")
    (Path(tmp) / "Changed.lean").write_text("\n".join(src))
    run(["lean", "-j2", "-s", "65536", "Changed.lean"], cwd=tmp, check=True)
    print("All matching ELF/app mutations fail both encoding and instruction checks")
