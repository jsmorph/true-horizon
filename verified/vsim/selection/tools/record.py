"""Check the distribution and record proof, code and test identities."""
from pathlib import Path
import json
import re

from artifact import ENTRIES, OUT, regions, sha

HERE = Path("vsim/selection")
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def load(name):
    return json.loads((OUT/name).read_text())


def check_hex(elf):
    # This fixture occupies one contiguous segment at 0x10000.
    records = (HERE/"dist/selection.hex").read_text().splitlines()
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
    elf = OUT/"selection.elf"
    check_hex(elf)
    linked = load("link.json")
    require(sha(elf.read_bytes()) == linked["elf_sha256"], "ELF changed")
    require((OUT/"libvsimselection.a").read_bytes() == (HERE/"dist/libvsimselection.a").read_bytes(),
            "archive changed")
    catalog = load("catalog.json")
    for entry, size in (("init",87), ("step",119)):
        item = catalog[entry]
        require(item["outputs"] == 25 and item["size"] == size, "context layout")
        require(4*item["rows"]+2 == linked["entries"]["vsim_selection_"+entry]["instructions"],
                "instruction count")
    replay = "vsim.selection.proof.Audit"
    require(f"replaying {replay} with --fresh" in (OUT/"fresh.txt").read_text(), "missing replay")
    roots = re.findall(r"^(\S+) #\[(.*?)\]$", (OUT/"Audit.log").read_text(), re.M)
    require(len({name for name,_ in roots}) == 42, "incomplete audit")
    for name,axes in roots:
        require(set(axes.split(", ")) <= set(AXIOMS), name)
    profile = json.loads((HERE/"profile.json").read_text())
    require(profile["abi"] == 1 and profile["maximum_step_gap_us_inclusive"] == 500000 and
            profile["return_delay_us"] == 3000000 and profile["preferred"] == "A" and
            profile["required_ports"] == {"A":[0,1],"B":[3,4]} and
            profile["additional_port_if_corrected"] == {"A":2,"B":5} and
            profile["port_session_indices"] == [0,1,4,2,3,4] and profile["use_kind"] == 3 and
            profile["bank"] == dict(offset=18000,maximum=36000,max_width=400,tolerance=800) and
            profile["pitch"] == dict(offset=9000,maximum=18000,max_width=200,tolerance=400),
            "inconsistent profile")
    tests = load("tests.json")
    tests["handoff"] = load("handoff.json")
    tests["gate_elf_sha256"] = sha(Path("build/vsim/vsim.elf").read_bytes())
    require(tests["gate_elf_sha256"] == json.loads(Path("vsim/evidence.json").read_text())["linked"]["elf"],
            "different gate")
    require(tests["three_event_scripts"] == 216 and tests["port_mode_combinations"] == 576 and
            tests["compiled_c_calls"] == 12 and tests["corrupted_report_fields"] == 30 and
            tests["handoff"]["gate_calls"] == 63 and tests["handoff"]["selector_calls"] == 18 and
            tests["oracle"] == {"vsim_selection_init":889,"vsim_selection_step":1849},
            "incomplete tests")
    files = ["dist/libvsimselection.a","dist/selection.hex","vsim_selection.h","profile.json"]
    return dict(component=profile["name"], version=profile["version"], abi=1,
                target="RV32IM ILP32F, little-endian",
                toolchain=dict(lean="4.36.0", leanexe="390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34",
                               esp_gcc="14.2.0_20250730", binutils="2.43.1"),
                sha256={f:sha((HERE/f).read_bytes()) for f in files}, linked=linked,
                context_bytes=476, retained_bytes=100, event_bytes=216, scratch_bytes=160,
                stack_bytes=0, device_accesses=0, fresh_kernel_replay=replay,
                allowed_axioms=AXIOMS, roots=sorted(name for name,_ in roots), tests=tests)


if __name__ == "__main__":
    (OUT/"evidence.json").write_text(json.dumps(evidence(),indent=2)+"\n")
