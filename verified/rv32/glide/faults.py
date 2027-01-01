"""Change both file views together and require independent Lean rejection."""
from pathlib import Path
from runpy import run_path
from subprocess import run
from tempfile import TemporaryDirectory

link = run_path("rv32/link.py")
app, controllers = link["app"], {}
link["image"]({}, controllers)
locate = run_path("rv32/glide/calls.py")["locate"]
sites = locate(app, {addr: name for name, (addr, _) in controllers.items()})
tests = []
# Remove acquire or release, change the ready flag, read seconds as score,
# loosen count, change stride, score source, threshold, gate, call, key
# destination, loop back edge and saved return address, respectively.
for name, i, mask in [
        ("publish", 1, 1 << 26), ("take", 3, 1 << 25), ("take", 1, 4 << 20),
        ("target", 0, 4 << 20), ("fill", 21, 1 << 20), ("fill", 41, 8 << 20),
        ("fill", 38, 4 << 20), ("fill", 49, 1 << 20), ("fill", 59, 1 << 15),
        ("fill", 75, 1 << 22), ("fill", 81, 4 << 7), ("fill", 89, 1 << 22),
        ("fill", 92, 4 << 20)]:
    addr, block = controllers[name]
    tests.append((addr+4*i, 4, mask, block, 4*i))

# Change the source of each compressed move, the key offset, and the
# post-target branch register. Match a whole window, even at halfword PCs.
raw = (app / "panel.ino.elf").read_bytes()
for pc, (name, caller, jump) in sites.items():
    if name in ("publish", "take"):
        start = jump.to_bytes(4, "little")
        if raw.count(start) != 1:
            raise ValueError("ambiguous owner call")
        i = raw.index(start)
        if name == "publish":
            off = 12 if "terrainWork" in caller else 4
            tests.append((pc+off,4,4 << 7,raw[i:i+off+4],off))
        else:
            for off, n, mask in [(-8,4,4 << 20),(8,2,4),(10,4,4 << 20),
                                 (30,4,4 << 7),(36,2,4),(38,4,4 << 7)]:
                tests.append((pc+off,n,mask,raw[i-8:i+42],off+8))
    if name not in ("fill", "target"):
        continue
    start = sites[pc][2].to_bytes(4, "little")
    n = 14 if name == "fill" else 16
    end = sites[pc+n-4][2].to_bytes(4, "little")
    candidates = []
    i = raw.find(start)
    while i >= 0:
        if raw.startswith(end, i+n-4):
            candidates.append(i)
        i = raw.find(start, i+1)
    if len(candidates) != 1:
        raise ValueError("ambiguous handoff")
    i = candidates[0]
    window = raw[i:i+n]
    # Disturb the incoming packet address, field source or exclusion
    # sentinel before any of the call and return transfers.
    if name == "target":
        before = [(-6, 2, 4), (-4, 2, 4), (-2, 2, 4)]
    elif pc == min(a for a, (target, _, _) in sites.items() if target == "fill"):
        before = [(-22, 4, 4 << 20), (-18, 4, 4 << 20), (-8, 2, 4)]
    else:
        before = [(-38, 4, 4 << 20), (-34, 2, 4), (-2, 2, 4)]
    for off, size, mask in before:
        tests.append((pc+off, size, mask, raw[i-38:i+n], off+38))
    for off, size, mask in ([(4, 2, 4), (6, 4, 4 << 20)] if name == "fill"
                            else [(4, 4, 1 << 15), (8, 2, 4), (10, 2, 4)]):
        tests.append((pc+off, size, mask, window, off))

# Both post-judge windows. Change the count load and increment, score
# stack source, field stride, score stores and last destination store.
windows = run_path("rv32/glide/scatter.py")["WINDOWS"]
views = {(a, n): None for _, a, n in windows}
link["image"](windows=views)
stack_pcs = set()
for name, a, n in windows:
    edits = ([(0,4,4 << 20), (4,4,4 << 20), (14,2,4), (30,2,16), (64,4,4 << 7)]
             if name == "Listed" else [(12,2,16), (44,4,4 << 7), (56,4,4 << 7)])
    for off, size, mask in edits:
        tests.append((a+off,size,mask,views[a,n],off))
        if size == 2 and off != 14:
            stack_pcs.add(a+off)

with TemporaryDirectory(dir="build/rv32") as tmp:
    out = Path(tmp) / app
    out.mkdir(parents=True)
    for ext in ("elf", "bin"):
        path = app / ("panel.ino."+ext)
        raw = path.read_bytes()
        changed = bytearray(raw)
        for pc, n, mask, block, off in tests:
            if raw.count(block) != 1:
                raise ValueError(f"ambiguous block at {pc:#x}")
            i = raw.index(block)+off
            w = int.from_bytes(raw[i:i+n], "little")
            changed[i:i+n] = (w ^ mask).to_bytes(n, "little")
        (out / path.name).write_bytes(changed)
    src = ["import rv32.glide.Mixed", "open P4 GlideRV.Bridge.Glue", "set_option maxHeartbeats 2200000"]
    for pc, n, _, block, off in tests:
        op = "stackOp" if pc in stack_pcs else "short" if n == 2 else "decode"
        val = int.from_bytes(block[off:off+n], "little")
        src.append(f"""def bad{pc} : Slice := ⟨{pc},glideApp% {pc} {n},glideElf% {pc} {n}⟩
example : bad{pc}.ok {n} = true ∧ ({op} {val}).isSome ∧
    bad{pc}.word.bind {op} ≠ {op} {val} := by decide +kernel""")
    (Path(tmp) / "Faults.lean").write_text("\n".join(src)+"\n")
    run(["lean", "-j2", "-s", "65536", "Faults.lean"], cwd=tmp, check=True)
    print(f"Lean rejected {len(tests)} matched ELF/app changes at packet, publication and handoff instructions")
