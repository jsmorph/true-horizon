"""Check the distribution and record proof, code and test identities."""
from pathlib import Path
import json
import re

from artifact import ENTRIES, OUT, regions, sha

HERE = Path("vsim/integrity")
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def load(name):
    return json.loads((OUT/name).read_text())


def check_hex(elf):
    # This fixture occupies one contiguous segment at 0x10000.
    records = (HERE/"dist/integrity.hex").read_text().splitlines()
    require(records[0] == ":020000021000EC" and records[-2:] ==
            [":0400000310000000E9",":00000001FF"], "wrong segment, entry or EOF")
    code = bytearray()
    for line in records[1:-2]:
        b = bytes.fromhex(line[1:])
        require(line.startswith(":") and len(b) == b[0]+5 and not sum(b)%256,
                "bad HEX length or checksum")
        require(b[3] == 0 and int.from_bytes(b[1:3],"big") == len(code), "bad HEX offset")
        code.extend(b[4:-1])
    body = bytearray()
    for _,pc,data,_ in regions(elf,ENTRIES).values():
        require(pc == 0x10000+len(body), "unexpected ELF layout")
        body.extend(data)
    require(body == code, "different instruction bytes")


def evidence():
    elf = OUT/"integrity.elf"
    check_hex(elf)
    linked = load("link.json")
    require(sha(elf.read_bytes()) == linked["elf_sha256"], "ELF changed")
    require((OUT/"libvsimintegrity.a").read_bytes() == (HERE/"dist/libvsimintegrity.a").read_bytes(),
            "archive changed")
    catalog = load("catalog.json")
    for entry, size in (("init",39), ("step",409)):
        item = catalog[entry]
        require(item["outputs"] == 21 and item["size"] == size, "context layout")
        require(4*item["rows"]+2 == linked["entries"]["vsim_integrity_"+entry]["instructions"],
                "instruction count")
    replay = "vsim.integrity.proof.Audit"
    require(f"replaying {replay} with --fresh" in (OUT/"fresh.txt").read_text(), "missing replay")
    roots = re.findall(r"^(\S+) #\[(.*?)\]$", (OUT/"Audit.log").read_text(), re.M)
    require(len({name for name,_ in roots}) == 27, "incomplete audit")
    for name,axes in roots:
        require(set(axes.split(", ")) <= set(AXIOMS), name)
    profile = json.loads((HERE/"profile.json").read_text())
    require(profile["abi"] == 1 and profile["interval_us_inclusive"] == [1,1000000] and
            profile["maximum_pairwise_difference_us_inclusive"] == 200 and
            profile["maximum_sample_gap_us_inclusive"] == 50000 and
            profile["clipped_codes"] == [0,65535] and profile["equal_comparisons_per_axis"] == 100,
            "inconsistent profile")
    tests = load("tests.json")
    tests["handoff"] = load("handoff.json")
    tests["gate_elf_sha256"] = sha((OUT/"gate.elf").read_bytes())
    require(tests["short_histories"] == 400 and tests["clock_grid"] == 27 and
            tests["compiled_c_calls"] == 106 and tests["handoff"]["native_calls_each"] == 128,
            "incomplete tests")
    files = ["dist/libvsimintegrity.a","dist/integrity.hex","vsim_integrity.h","profile.json"]
    return dict(component=profile["name"], version=profile["version"], abi=1,
                target="RV32IM ILP32F, little-endian",
                toolchain=dict(lean="4.36.0", leanexe="390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34",
                               esp_gcc="14.2.0_20250730", binutils="2.43.1"),
                sha256={f:sha((HERE/f).read_bytes()) for f in files}, linked=linked,
                context_bytes=1636, retained_bytes=84, event_bytes=52, scratch_bytes=1500,
                stack_bytes=0, device_accesses=0, fresh_kernel_replay=replay,
                allowed_axioms=AXIOMS, roots=sorted(name for name,_ in roots), tests=tests)


if __name__ == "__main__":
    (OUT/"evidence.json").write_text(json.dumps(evidence(),indent=2)+"\n")
