"""Record evidence only after successful tests and a fresh replay."""
from pathlib import Path
import json
import re

from artifact import ENTRIES, OUT, regions, sha
from reference import BLOBS, PIN

HERE = Path("vsim/pair")
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def check_hex(elf):
    # Fixed single-segment fixture. Require exactly the contiguous code,
    # its entry address and EOF. Check each Intel HEX record independently.
    rows = regions(elf, ENTRIES)
    base = rows["vsim_pair_init"][1]
    buf = bytearray()
    for _, pc, body, _ in rows.values():
        need(pc == base + len(buf), "non-contiguous ELF")
        buf.extend(body)
    lines = (HERE / "dist/pair.hex").read_text().splitlines()
    need(lines[0] == ":020000021000EC" and base == 0x10000, "wrong HEX segment")
    need(lines[-2:] == [":0400000310000000E9", ":00000001FF"], "wrong entry or EOF")
    actual = bytearray()
    for line in lines[1:-2]:
        raw = bytes.fromhex(line[1:])
        need(line.startswith(":") and raw[0] + 5 == len(raw) and sum(raw) % 256 == 0,
             "malformed HEX record")
        need(raw[3] == 0 and int.from_bytes(raw[1:3], "big") == len(actual), "wrong offset")
        actual.extend(raw[4:-1])
    need(buf == actual, "different executable bytes")


def evidence():
    elf = OUT / "pair.elf"
    check_hex(elf)
    linked = json.loads((OUT / "link.json").read_text())
    need(linked["elf_sha256"] == sha(elf.read_bytes()), "ELF changed")
    need((OUT / "libvsimpair.a").read_bytes() == (HERE / "dist/libvsimpair.a").read_bytes(),
         "archive changed")
    replay = "vsim.pair.proof.Audit"
    need(f"replaying {replay} with --fresh" in (OUT / "fresh.txt").read_text(), "no replay")
    roots = re.findall(r"^(\S+) #\[(.*?)\]$", (OUT / "Audit.log").read_text(), re.M)
    need(len({name for name, _ in roots}) == 24, "incomplete audit")
    for name, axes in roots:
        need(set(axes.split(", ")) <= set(ALLOWED), name)
    profile = json.loads((HERE / "profile.json").read_text())
    need(profile["abi"] == 1 and profile["slots"] == 2 and
         profile["arrival_window_us_inclusive"] == [0, 250000] and
         profile["week_ms_exclusive"] == 604800000 and profile["valid_value"] == 1 and
         profile["count_per_kind"] == 1, "wrong profile")
    catalog = json.loads((OUT / "catalog.json").read_text())
    for entry in ("init", "step"):
        spec = catalog[entry]
        need(spec["outputs"] == 37 and spec["size"] == (49 if entry == "init" else 436),
             "wrong memory layout")
        need(4 * spec["rows"] + 2 == linked["entries"]["vsim_pair_" + entry]["instructions"],
             "instruction count")
    tests = json.loads((OUT / "tests.json").read_text())
    need(tests["calls"]["interleavings"] == 120 and tests["calls"]["exhaustive_logs"] == 585
         and tests["calls"]["reused_epochs"] == 240 and len(tests["imu"]) == 7
         and tests["c_caller"] == {str(us): "pass" for us in (249999, 250000, 250001)},
         "incomplete test evidence")
    files = ["dist/libvsimpair.a", "dist/pair.hex", "vsim_pair.h", "profile.json"]
    return dict(component=profile["name"], version=profile["version"], abi=1,
                target="RV32IM ILP32F, little-endian",
                toolchain=dict(lean="4.36.0", leanexe="390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34",
                               esp_gcc="14.2.0_20250730", binutils="2.43.1"),
                reference=dict(repo="jsmorph/imu", revision=PIN, git_blobs=BLOBS),
                sha256={f: sha((HERE / f).read_bytes()) for f in files}, linked=linked,
                slots=2, deadline_us=250000, context_bytes=1744, retained_bytes=148,
                event_bytes=36, scratch_bytes=1560, stack_bytes=0, device_accesses=0,
                fresh_kernel_replay=replay, allowed_axioms=ALLOWED,
                roots=sorted(name for name, _ in roots),
                tests=tests)


if __name__ == "__main__":
    (OUT / "evidence.json").write_text(json.dumps(evidence(), indent=2) + "\n")
