"""Change one destination in each routine in BOTH inputs and test the Lean predicates."""
from pathlib import Path
from runpy import run_path
from subprocess import run
from tempfile import TemporaryDirectory


link = run_path("rv32/link.py")
app, blocks, controllers = link["app"], {}, {}
layout = link["image"](blocks, controllers)
link["require"](len(blocks) == len(link["leaves"]), "expected the glide build")
with TemporaryDirectory(dir="build/rv32") as tmp:
    out = Path(tmp) / app
    out.mkdir(parents=True)
    src = ["import rv32.glide.More", "import rv32.glide.TileProof","import rv32.glide.Scaling","import rv32.glide.Root","import rv32.glide.Nearest", "open GlideRV", "set_option maxRecDepth 50000",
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

# Retarget the signed JALR displacement by four in a long call, keeping
# both files equal and even updating the candidate decoded immediate.
targets = {a: name for name, (a, _) in blocks.items()}
targets[layout[1]-52] = "dispatch"
sites = run_path("rv32/glide/calls.py")["locate"](app, targets)
for pc, (name, _, pair) in sites.items():
    if pair >> 32 and name != "dispatch":
        with TemporaryDirectory(dir="build/rv32") as tmp:
            out = Path(tmp) / app
            out.mkdir(parents=True)
            original = pair.to_bytes(8, "little")
            changed = pair ^ (4 << 52)
            for ext in ("elf", "bin"):
                path = app / ("panel.ino." + ext)
                buf = path.read_bytes()
                link["require"](buf.count(original) == 1, "ambiguous long call")
                (out / path.name).write_bytes(buf.replace(original, changed.to_bytes(8, "little")))
            (Path(tmp) / "Long.lean").write_text(f"""import rv32.glide.Calls
open GlideRV
def changed : LongSite := ⟨{pc},pc_{name},glideApp% {pc} 8,glideElf% {pc} 8,
  {changed >> 12 & 1048575},{changed >> 52}⟩
example : changed.app = changed.elf ∧ changed.app ≠ site_{pc}.app ∧
  changed.good = false := by decide +kernel
""")
            run(["lean", "-j2", "-s", "65536", "Long.lean"], cwd=tmp, check=True)
            print("Lean rejected the retargeted AUIPC/JALR pair in both images")
            break

# Change the actual load of Watch.margin to a valid load of Watch.now.
# Regenerate the proposed script as well, so matching ELF and app, a legal
# instruction and a consistent decoder cannot hide a wrong data dependency.
for symbol, op, mutant, expected in (
        ("notify", 0x0045a503, 0x0005a503, "call0"),
        # Shift the packed headwind by 15 instead of 16.
        ("flight", 0x0104d693, 0x00f4d693, "call9"),
        # Request the third corner twice, confuse field distance with
        # elevation and pass the reserve instead of the radial stride.
        ("grid", 0x00300693, 0x00200693, "call6"),
        ("field", 0x01452603, 0x01852603, "call0"),
        ("ray", 0x00c42683, 0x00842683, "call1"),
        # Read length as incumbent credit, then read the challenger's
        # score instead of the incumbent's in the settlement call.
        ("rank", 0x00c42683, 0x00842683, "call1"),
        ("choose", 0x0147a683, 0x01492683, "call1"),
        # Test the selected airport ID for reachability in place of the level.
        ("choose", 0x0144a503, 0x0484a503, "call2")):
    with TemporaryDirectory(dir="build/rv32") as tmp:
        out = Path(tmp) / app
        out.mkdir(parents=True)
        addr, code = controllers[symbol]
        original = op.to_bytes(4, "little")
        wrong = mutant.to_bytes(4, "little")
        link["require"](code.count(original) == 1, f"review changed {symbol} instruction")
        altered = code.replace(original, wrong)
        for ext in ("elf", "bin"):
            path = app / ("panel.ino." + ext)
            buf = path.read_bytes()
            link["require"](buf.count(code) == 1, "ambiguous controller")
            (out / path.name).write_bytes(buf.replace(code, altered))
        targets = {a: name for name, (a, _) in blocks.items()}
        targets[layout[1]-52] = "dispatch"
        sites = run_path("rv32/glide/calls.py")["locate"](out, targets)
        script = Path(tmp) / "WrongLoad.lean"
        run_path("rv32/glide/bridge.py")["prove"](symbol, {symbol: (addr, altered)}, sites, script)
        result = run(["lean", "-j2", "-s", "65536", script.name], cwd=tmp, capture_output=True, text=True)
        report = result.stdout + result.stderr
        if not (result.returncode == 1 and expected in report and "type mismatch" in report):
            raise RuntimeError(f"{symbol} test did not fail at the argument proof\n"+report[:1200])
        print(f"Regenerated {symbol} proof rejected the matching ELF/app mutation at {expected}")
