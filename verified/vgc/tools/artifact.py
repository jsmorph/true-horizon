"""VGC inventory, link validation and Lean goals. Run from verified/."""
import argparse
import hashlib
import json
import re
import struct
from pathlib import Path

HERE = Path("vgc")
OUT = Path("build/vgc")
BASELINE = "f4131e09a7acc86745c789be38f52e1ddff7e03e"
VERSION = "0.1.0"
# Scope is deliberately independent of Horizon-specific C++ controllers.
ENTRIES = ("project wind costs start point smooth eligible plan rayScan fieldScan "
           "quant horizonEnd cell vertex peak priority bestScan settleChoice hold "
           "filterStep projection alert thresholds levels resolve pace forward nearest permit").split()
LOOPS = {"rayScan": "true", "fieldScan": "false", "bestScan": None}
SCALARS = "start smooth eligible plan horizonEnd priority forward nearest permit".split()


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def recorded():
    regions = json.loads(Path("rv32/glide/evidence.json").read_text())["regions"]
    require({n[6:] for n in regions if n.startswith("glide_")} == set(ENTRIES),
            "Review changed recorded VGC inventory")
    return {n: regions["glide_" + n] for n in ENTRIES}


def prepare():
    OUT.mkdir(parents=True, exist_ok=True)
    asm = Path("build/rv32/Glide.S").read_text()
    sections = re.findall(r"(?ms)^\.section \.text\.glide_(\w+),[^\n]+\n.*?^\.size glide_\1, [^\n]+\n", asm)
    require(len(sections) == len(set(sections)) and set(sections) == set(ENTRIES) | {"limit", "advance"},
            "Review changed Lean emitter inventory")
    # Do not export the two extra intermediates outside the recorded scope.
    selected = []
    for n in ENTRIES:
        match = re.search(r"(?ms)^\.section \.text\.glide_" + n + r",[^\n]+\n.*?^\.size glide_" + n + r", [^\n]+\n", asm)
        require(match is not None, n)
        selected.append(match.group())
    (OUT / "VGC.S").write_text(".option push\n.option norvc\n.option norelax\n" + "".join(selected) + ".option pop\n")


def symbols(path, *, expected=None):
    """Locate exact global function symbols and file-backed executable segments."""
    b = Path(path).read_bytes()
    require(b[:7] == b"\x7fELF\x01\x01\x01" and len(b) >= 52, "Not ELF32 LE")
    require(struct.unpack_from("<HH", b, 16) == (2, 243), "Not an RV32 executable")
    require(struct.unpack_from("<I", b, 36)[0] & 6 == 2, "Expected ILP32F ELF")
    ph, sh = struct.unpack_from("<II", b, 28)
    plen, pn, slen, sn = struct.unpack_from("<HHHH", b, 42)
    require(plen == 32 and pn and ph + pn * plen <= len(b), "Invalid program table")
    require(slen == 40 and sn and sh + sn * slen <= len(b), "Invalid section table")
    segs = []
    for i in range(pn):
        kind, off, addr, _, length, mem, flags, _ = struct.unpack_from("<8I", b, ph + i*plen)
        if kind == 1 and flags & 1:
            require(length <= mem and off+length <= len(b) and addr+length <= 2**32, "Invalid segment")
            segs.append((addr, b[off:off+length]))
    sections = [struct.unpack_from("<10I", b, sh+i*slen) for i in range(sn)]
    names = {"glide_" + n: n for n in ENTRIES}
    found = {}
    for _, kind, _, _, off, size, link, _, _, stride in sections:
        if kind != 2:
            continue
        require(stride == 16 and size % stride == 0 and off+size <= len(b) and link < sn, "Invalid symbol table")
        st = sections[link]
        require(st[1] == 3 and st[4]+st[5] <= len(b), "Invalid string table")
        strings = b[st[4]:st[4]+st[5]]
        for i in range(off, off+size, stride):
            name, a, n, info, _, ix = struct.unpack_from("<IIIBBH", b, i)
            require(name < len(strings), "Bad symbol name")
            symbol = strings[name:strings.index(0, name)].decode("utf8")
            if symbol not in names or ix == 0:
                continue
            require(info == 0x12 and symbol not in found and ix < sn and sections[ix][2] & 6 == 6,
                    f"Invalid/duplicate function {symbol}")
            require(a % 4 == 0 and n > 0 and n % 4 == 0 and a+n < 2**32, "Invalid function range")
            overlap = [(v, data) for v, data in segs if a < v+len(data) and v < a+n]
            require(len(overlap) == 1, f"Ambiguous segment for {symbol}")
            v, data = overlap[0]
            require(v <= a and a+n <= v+len(data), f"Truncated function {symbol}")
            found[symbol] = (a, data[a-v:a-v+n])
    # Existing release/final-image checks require all exports. An isolated
    # benchmark can explicitly declare the exact subset retained by GC.
    required = set(names) if expected is None else set(expected)
    require(required and required <= set(names) and set(found) == required, "Unexpected VGC symbol inventory")
    spans = sorted((a,a+len(data)) for a,data in found.values())
    require(all(hi <= lo for (_,hi),(lo,_) in zip(spans,spans[1:])), "Overlapping VGC functions")
    return {n:found["glide_"+n] for n in ENTRIES if "glide_"+n in required}


def goals(path, output, *, compare=True, expected=None):
    rows = symbols(path, expected=expected)
    old = recorded()
    src = ["import vgc.proof.Elf", "import rv32.glide.More", "import rv32.glide.TileProof",
           "import rv32.glide.Scaling", "import rv32.glide.Root", "import rv32.glide.Nearest",
           "open P4 GlideRV", "namespace VGC", "set_option Elab.async false",
           "set_option maxRecDepth 50000", "set_option maxHeartbeats 6000000"]
    images = []
    for n, (a, data) in rows.items():
        length = len(data)
        if compare:
            require(data.hex() == old[n]["little_endian"] and digest(data) == old[n]["sha256"],
                    f"{n} differs from previously verified bytes")
        rule = n[:1].upper()+n[1:]+"Rule"
        if n == "bestScan":
            contract, tactic, lemma = "Stream.Checked pc_bestScan bytes_bestScan bestScan BestRule", "Stream.checkLoop", "best_correct"
        elif n in LOOPS:
            mode = LOOPS[n]
            contract = f"Stream.Checked pc_{n} bytes_{n} (Stream.scan {mode}) (Stream.ScanRule {mode})"
            tactic, lemma = "Stream.checkLoop", f"Stream.scan_correct {mode}"
        else:
            contract = f"Verified pc_{n} bytes_{n} {n} {rule}"
            tactic, lemma = "verify", f"{n}_correct"
        images.append(f'("{n}", pc_{n}, bytes_{n})')
        src.append(f"""
def pc_{n} : W := {a}
def bytes_{n} : List UInt8 := vgcElf% {a} {length}
theorem {n}_file : {contract} := by
  apply {tactic}
  · decide +kernel
  · decide +kernel
  · exact {lemma}
#print axioms {n}_file
open Lean in
run_cmd do
  for ax in ← collectAxioms ``{n}_file do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {{ax}} in {n}_file"
""")
    src += ["def images : List (String × W × List UInt8) := [", ",\n".join(images)+"]", "end VGC", ""]
    Path(output).write_text("\n".join(src))
    return rows


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest="cmd", required=True)
    sub.add_parser("prepare")
    g = sub.add_parser("goals")
    g.add_argument("elf")
    g.add_argument("output")
    # Only the negative-control harness uses this flag; normal verification
    # checks both the prior bytes and the actual decoded instruction theorem.
    g.add_argument("--negative-control", action="store_true")
    args = p.parse_args()
    if args.cmd == "prepare":
        prepare()
    else:
        rows = goals(args.elf, args.output, compare=not args.negative_control)
        print(f"{len(rows)} VGC symbol regions, {sum(len(v) for _,v in rows.values())} bytes")


if __name__ == "__main__":
    main()
