"""Produce Lean goals for the linked block. Lean rechecks every fetch and step."""
from os import environ
from hashlib import sha256
from pathlib import Path
from struct import unpack_from, unpack

glide = environ.get("GLIDE_P4") == "1"
app = Path("build/core") / ("glide" if glide else "dwell") / "p4"
leaves = ["project", "wind", "costs", "start", "point", "smooth", "eligible",
          "plan", "rayScan", "fieldScan", "quant", "horizonEnd", "cell", "vertex", "peak",
          "priority", "bestScan", "settleChoice", "hold", "filterStep", "projection", "alert", "thresholds", "levels", "resolve", "pace", "forward", "nearest", "permit"]
dest = Path("build/rv32/rv32/Linked.lean")
dispatch = "_ZN5dwell8dispatchERN5glide5PanelEmtNS0_5EventE"
names = ["begin", "end", "quiet", "shrinking", "short", "better"]


def require(test, what):
    if not test:
        raise ValueError(what)


def image(collect=None, controllers=None, windows=None):
    elf = (app / "panel.ino.elf").read_bytes()
    fw = (app / "panel.ino.bin").read_bytes()
    require(elf[:6] == b"\x7fELF\x01\x01" and unpack_from("<HH", elf, 16) == (2, 243),
            "expected RV32 little-endian executable")
    ph, sh = unpack_from("<II", elf, 28)
    plen, pn, slen, sn = unpack_from("<HHHH", elf, 42)
    sections = [unpack_from("<10I", elf, sh + i*slen) for i in range(sn)]
    symbols = {}
    sizes = {}
    wanted = ["glide_"+n for n in leaves] if glide else []
    if glide:
        wanted += ["horizon_notify", "horizon_flight", "horizon_grid", "horizon_ray", "horizon_field", "horizon_rank", "horizon_choose",
                   "horizon_publish", "horizon_take", "horizon_target", "horizon_fill"]
    for _, kind, _, _, off, size, link, _, _, stride in sections:
        if kind != 2:
            continue
        for i in range(off, off+size, stride):
            name, addr, count, info, _, ix = unpack_from("<IIIBBH", elf, i)
            if not ix or not info >> 4:
                continue
            pos = sections[link][4] + name
            symbol = elf[pos:elf.index(0, pos)].decode()
            if symbol not in wanted + ["dwell_"+n for n in names] + ["_ZN5dwell5wordsE", dispatch]:
                continue
            require(symbol not in symbols, "duplicate " + symbol)
            if symbol == "_ZN5dwell5wordsE":
                require(count == 8216 and sections[ix][2] & 3 == 3, "state layout")
            else:
                require(sections[ix][2] & 6 == 6, "non-executable " + symbol)
            symbols[symbol] = addr
            sizes[symbol] = count
    base = symbols["_ZN5dwell5wordsE"]
    addrs = [symbols["dwell_"+n] for n in names]
    start, end, *exits = addrs
    require(symbols[dispatch] + 13*4 == start, "review changed argument setup")
    require(end-start == 53*4 and all(x % 4 == 0 for x in addrs + [base]), f"layout {addrs}")
    require(len(set(exits)) == 4 and all(x < start or x >= end for x in exits), "continuations")
    segments = []
    for i in range(pn):
        kind, off, addr, _, size, _, flags, _ = unpack_from("<8I", elf, ph+i*plen)
        if kind == 1 and flags & 1:
            segments.append((addr, elf[off:off+size]))
    require(fw[0] == 0xe9 and unpack_from("<H", fw, 12)[0] == 18, "ESP32-P4 app required")
    require(fw[23] == 1 and sha256(fw[:-32]).digest() == fw[-32:], "app digest")
    packed = []
    pos = 24
    for _ in range(fw[1]):
        addr, size = unpack_from("<II", fw, pos)
        pos += 8
        require(pos + size <= len(fw)-32, "truncated ESP segment")
        packed.append((addr, fw[pos:pos+size]))
        pos += size

    def take(segs, a, n):
        overlaps = [(v, data) for v, data in segs if a < v+len(data) and v < a+n]
        require(len(overlaps) == 1, f"ambiguous or absent segment at {a:#x}")
        v, data = overlaps[0]
        require(v <= a and a+n <= v+len(data), "crosses segment")
        return data[a-v:a-v+n]

    if windows is not None:
        for a, n in windows:
            code = take(packed, a, n)
            require(code == take(segments, a, n), f"caller mismatch at {a:#x}")
            windows[a, n] = code

    for a, n in [(symbols[dispatch], end-symbols[dispatch])] + [(v, 4) for v in exits]:
        require(take(segments, a, n) == take(packed, a, n), f"ELF/app mismatch at {a:#x}")
    regions = [(symbols[dispatch], end)]
    for symbol in wanted:
        a, n = symbols[symbol], sizes[symbol]
        require(0 < n <= 512 and a % 4 == n % 4 == 0 and a+n < 2**32, symbol)
        require(all(a+n <= lo or hi <= a for lo, hi in regions), "overlap")
        regions.append((a, a+n))
        code = take(packed, a, n)
        require(code == take(segments, a, n), "ELF/app mismatch " + symbol)
        if symbol.startswith("horizon_"):
            if controllers is not None:
                controllers[symbol[8:]] = (a, code)
        elif collect is not None:
            collect[symbol[6:]] = (a, code)
            print(symbol, hex(a), n, sha256(code).hexdigest())
    block = take(packed, symbols[dispatch], end-symbols[dispatch])
    print("SHA256", sha256(fw).hexdigest(), "app,", sha256(block).hexdigest(), "dispatch")
    return base, start, exits, unpack("<66I", block)


# Addresses in the last four jumps depend on the linker. Every proposed
# instruction and postcondition below has to agree with LeanExe.RV32.step.
plan = """lw 6 5 0
addi 6 6 1
slli 6 6 16
srli 6 6 16
beq 6 0 42
srli 1 6 5
slli 1 1 2
add 1 5 1
lw 7 1 24
addi 1 0 1
sll 1 1 6
and 7 7 1
bne 7 0 42
lw 7 5 8
addi 1 0 2
beq 7 1 34
lw 7 5 16
bne 7 6 29
lw 7 5 4
lw 1 5 12
sub 7 7 1
lw 1 5 20
add 7 7 1
bltu 7 1 32
lui 1 1
addi 1 1 904
bgeu 7 1 32
sw 7 5 20
jal 44
sw 6 5 16
sw 0 5 20
jal 44
addi 7 0 3
sw 7 5 8
srli 1 6 5
slli 1 1 2
add 1 5 1
addi 7 0 1
sll 6 7 6
lw 7 1 24
or 7 7 6
sw 7 1 24
sw 0 5 16
sw 0 5 20
lw 7 5 4
sw 7 5 12
lw 6 5 8
beq 6 0 53
addi 1 0 1
beq 6 1 54
addi 1 0 2
beq 6 1 55
jal 56""".splitlines()


def generate(base, start, exits, words):
    yield """import rv32.Steps
open LeanExe.RV32
namespace Dwell
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
deriving instance DecidableEq for Instr
"""
    yield f"def B : UInt32 := {base}"
    yield f"def entry : UInt32 := {start}"
    yield f"def functionPC : UInt32 := {start-52}"
    yield "def prologue : List UInt32 := [" + ", ".join(map(hex, words[:13])) + "]"
    yield "def words : List UInt32 := [" + ", ".join(map(hex, words[13:])) + "]"
    yield """def code : Code := fun pc =>
  if entry ≤ pc ∧ pc % 4 = 0 then words[(pc.toNat - entry.toNat) / 4]? else none
abbrev K (c : Context) (Q : State → Prop) := Reaches c code Q
variable {c : Context} {Q : State → Prop} {a b d : UInt32} {m : Mem}
"""
    pcs = [start + 4*i for i in range(len(plan))] + exits
    for n, pc in enumerate(pcs):
        yield f"def p{n} : UInt32 := {pc}"
    reg = {0: "0", 1: "a", 5: "B", 6: "b", 7: "d"}
    ops = {"sll": "<<<", "and": "&&&", "or": "|||", "add": "+", "sub": "-",
           "srli": ">>>", "slli": "<<<", "addi": "+"}
    for i, line in enumerate(plan):
        op, *fields = line.split()
        args = list(map(int, fields))
        out = {**reg}
        mem = "m"
        to = i+1
        cond = extra = ""
        proof = []
        if op.startswith("b") or op == "jal":
            target = args.pop()
            diff = pcs[target] - pcs[i]
            if op == "jal":
                args = [0, diff >> 20 & 1, diff >> 1 & 1023, diff >> 11 & 1, diff >> 12 & 255]
                to = target
            else:
                x, y = (reg[n] for n in args)
                cond = {"beq": f"{x} = {y}", "bne": f"{x} ≠ {y}",
                        "bltu": f"{x} < {y}", "bgeu": f"{y} ≤ {x}"}[op]
                args += [diff >> 12 & 1, diff >> 5 & 63, diff >> 1 & 15, diff >> 11 & 1]
        elif op in ("lw", "sw"):
            r, src, offset = args
            addr = f"({reg[src]} + {offset})"
            if src == 5:
                extra = " (hb : c.base = B)"
                proof += ["simp only [exec, x5]"]
            else:
                extra = f" (hs : Slot c.base {addr})"
                proof += ["simp only [exec]"]
            if op == "lw":
                out[r] = f"(load32 m {addr})"
                proof += ["rw [readRam, Option.map_some]"]
            else:
                args = [r, src, 0, offset]
                mem = f"(store32 m {addr} {reg[r]})"
                proof += ["rw [writeRam, Option.map_some]"]
            proof += ["case h => " + ("rw [hb]; unfold Slot; decide +kernel" if src == 5 else "exact hs")]
            if op == "lw":
                proof += [f"simp only [set{r}]"]
            if src == 5:
                proof += ["rw [hb]"]
        else:
            r, src, *rest = args
            if op == "lui":
                out[r] = str(src * 4096)
            else:
                right = str(rest[0]) if op.endswith("i") else reg[rest[0]]
                if op == "sll":
                    right = f"({right} % 32)"
                out[r] = right if op == "addi" and src == 0 else f"({reg[src]} {ops[op]} {right})"
            if src == 5:
                extra = " (hb : c.base = B)"
            proof += [f"simp only [exec, set{r}" + (", x5, hb" if src == 5 else "") + "]"]
        inst = "(." + op + " " + " ".join(map(str, args)) + ")"
        yield f"theorem fetch{i} : (code p{i}).bind decode = some {inst} := by decide +kernel"
        for taken in ([True, False] if cond else [False]):
            suffix = ("yes" if taken else "no") if cond else ""
            hyp = (" (h : " + ("" if taken else "¬ ") + f"({cond}))") if cond else ""
            dst = target if taken else to
            yield f"theorem i{i}{suffix}{extra}{hyp}"
            yield f"    (k : K c Q p{dst} {out[1]} {out[6]} {out[7]} {mem}) : K c Q p{i} a b d m := by"
            yield "  refine advance _ _ _ _ _ _ ?_ k"
            yield f"  rw [execute _ _ _ _ _ _ _ _ fetch{i}]"
            if cond:
                yield "  simp only [exec]"
                yield "  rw [ite_eq_" + ("left" if taken else "right") + " (by exact h)]"
            if op == "jal":
                yield "  simp only [exec]"
            if taken or op == "jal":
                yield "  rw [jump, ite_eq_left]"
                yield "  case hc => simp only [snap]; decide +kernel"
            for tactic in proof:
                yield "  " + tactic
            yield "  rfl"
    yield "end Dwell"


if __name__ == "__main__":
    dest.parent.mkdir(parents=True, exist_ok=True)
    blocks = {}
    controllers = {}
    layout = image(blocks, controllers)
    dest.write_text("\n".join(generate(*layout)) + "\n")
    if glide:
        from runpy import run_path
        run_path("rv32/glide/goals.py")["generate"](blocks)
        sites = run_path("rv32/glide/calls.py")["generate"](app, blocks, layout[1]-52, controllers)
        run_path("rv32/glide/bridge.py")["generate"](controllers, sites)
        run_path("rv32/glide/ports.py")["generate"](controllers)
