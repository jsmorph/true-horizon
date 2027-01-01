"""Propose direct call sites in RV32IMC function bodies for independent Lean checks."""
from pathlib import Path
from struct import unpack_from


def locate(app, targets):
    data = (app / "panel.ino.elf").read_bytes()
    offset = unpack_from("<I", data, 32)[0]
    length, count = unpack_from("<HH", data, 46)
    sections = [unpack_from("<10I", data, offset + length*i) for i in range(count)]
    found = {}
    for _, kind, _, _, off, size, link, _, _, stride in sections:
        if kind != 2:
            continue
        for i in range(off, off+size, stride):
            name, addr, n, info, _, ix = unpack_from("<IIIBBH", data, i)
            if info & 15 != 2 or not n or not 0 < ix < len(sections):
                continue
            _, _, flags, base, pos, span, *_ = sections[ix]
            if flags & 6 != 6:
                continue
            if not base <= addr < addr+n <= base+span:
                raise ValueError("malformed ELF function")
            # Decode instruction lengths from the function's entry PC.
            pc = addr
            while pc+4 <= addr+n:
                insn = unpack_from("<I", data, pos+pc-base)[0]
                if insn & 4095 == 0xef:  # jal ra, offset
                    displacement = ((insn >> 21 & 1023) << 1 | (insn >> 20 & 1) << 11 |
                                    insn & 0xff000) - (insn >> 31 << 20)
                    target = pc+displacement
                    if target in targets:
                        index = sections[link][4]+name
                        caller = data[index:data.index(0, index)].decode()
                        found[pc] = (targets[target], caller, insn)
                # A long direct call uses x1 as both temporary and link register.
                if insn & 4095 == 0x097 and pc+8 <= addr+n:
                    second = unpack_from("<I", data, pos+pc-base+4)[0]
                    if second & 0xfffff == 0x080e7:
                        low = (second >> 20) - ((second >> 31) << 12)
                        target = (pc+(insn & 0xfffff000)+low) & 0xfffffffe
                        if target in targets:
                            index = sections[link][4]+name
                            caller = data[index:data.index(0, index)].decode()
                            found[pc] = (targets[target], caller, insn | second << 32)
                pc += 4 if insn & 3 == 3 else 2
    missing = set(targets.values()) - {item[0] for item in found.values()}
    if missing:
        raise ValueError(f"missing direct calls to {sorted(missing)}")
    return dict(sorted(found.items()))


def generate(app, blocks, entry, controllers):
    targets = {addr: name for name, (addr, _) in blocks.items()}
    targets[entry] = "dispatch"
    extra = {"horizon_"+k: a for k, (a, _) in controllers.items()}
    targets.update({a: k for k, a in extra.items()})
    sites = locate(app, targets)
    lines = ["import rv32.glide.Linked", "import rv32.glide.Sites", "namespace GlideRV",
             "set_option Elab.async false", "set_option maxRecDepth 30000",
             "set_option maxHeartbeats 6000000"]
    for pc, (name, _, insn) in sites.items():
        target = "Dwell.functionPC" if name == "dispatch" else "pc_"+name
        if name in extra:
            target = str(extra[name])
        if insn >> 32:
            lines.append(f"""
def site_{pc} : LongSite := ⟨{pc},{target},glideApp% {pc} 8,glideElf% {pc} 8, {insn >> 12 & 1048575}, {insn >> 52}⟩
theorem site_{pc}_good : site_{pc}.good = true := by decide +kernel""")
            continue
        lines.append(f"""
def site_{pc} : Site := ⟨{pc},{target},glideApp% {pc} 4,glideElf% {pc} 4, {insn >> 31}, {insn >> 21 & 1023}, {insn >> 20 & 1}, {insn >> 12 & 255}⟩
theorem site_{pc}_good : site_{pc}.good = true := by decide +kernel""")
    lines += ["end GlideRV", ""]
    Path("build/rv32/rv32/glide/Calls.lean").write_text("\n".join(lines))
    print(f"Checking {len(sites)} direct calls to {len(targets)} regions")
    return sites
