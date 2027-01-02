"""Record the completed standalone build/check run; not a substitute for proof replay."""
import json
import re
from pathlib import Path
from os import environ
from artifact import BASELINE, VERSION, ENTRIES, OUT, symbols, recorded, digest, require

PROOFS = ("Equations Rules Wind Costs Point FileCore Blocks Termination Scan ScanProof LoopFile More "
          "QuantProof Root Nearest TileProof Choice Latches Filters Scaling Run Programs Stream Pipeline "
          "Quant Numerics Tiles Decision Emit").split()

def sha(path):
    return digest(Path(path).read_bytes())

def main():
    rows = symbols(OUT/"vgc.elf")
    old = recorded()
    proof = (OUT/"proof.txt").read_text()
    fresh = (OUT/"fresh.txt").read_text()
    replay = (OUT/"replay.txt").read_text()
    neg = (OUT/"negative.txt").read_text()
    require("replaying vgc.proof.Linked with --fresh" in fresh, "Missing fresh kernel replay")
    require("Kernel rejected 29 mutated linked functions" in neg, "Missing negative proof control")
    counts = {k:int(v) for k,v in re.findall(r"^(\w+): (\d+)$", replay,re.M)}
    require(set(counts)==set(ENTRIES) and min(counts.values())>0 and
            f"{sum(counts.values())} independent reference rows agree" in replay,
            "Incomplete reference replay")
    require(sum(counts.values()) == len((OUT/"cases").read_text().splitlines()), "Replay corpus changed")
    allowed = {"propext","Classical.choice","Quot.sound"}
    regions = {}
    for n,(a,data) in rows.items():
        name = f"VGC.{n}_file"
        m = re.search(rf"^'{re.escape(name)}' depends on axioms: \[([^\]]*)\]$", proof, re.M)
        require(m is not None, f"No theorem audit for {n}")
        axioms = sorted(m[1].split(", ")) if m[1] else []
        require(set(axioms)<=allowed, f"Unexpected axiom in {n}")
        require(data.hex()==old[n]["little_endian"],f"Historical byte mismatch {n}")
        regions["glide_"+n] = dict(address=hex(a),bytes=len(data),sha256=digest(data),
            little_endian=data.hex(),theorem=name,axioms=axioms,reference_rows=counts[n])
    deps = ["rv32/Bytes.lean", "rv32/glide/model.py", "rv32/glide/emit.sh"] + [
        "rv32/glide/"+n+".lean" for n in PROOFS]
    deps += ["vgc/"+n for n in ("Makefile","include/vgc.h","proof/Elf.lean","tests/Replay.lean",
        "tests/reference.py","tools/artifact.py","tools/build.sh","tools/prove.sh","tools/check.sh","tools/negative.py","tools/record.py")]
    report = {
        "component":"Verified Glide Core", "version": VERSION, "abi":1, "target":"RV32IMAF / ILP32F",
        "lean":"4.36.0", "leanexe":"390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34",
        "reference_checkpoint":BASELINE, "historical_byte_match":True,
        "toolchain": (OUT/"compiler.txt").read_text().strip(),
        "archive_sha256":sha(OUT/"libvgc.a"), "fixture_elf_sha256":sha(OUT/"vgc.elf"),
        "assembly_sha256":sha(OUT/"VGC.S"), "machine_model_sha256":sha("build/rv32/rv32/glide/Machine.lean"),
        "generated_proof_sha256":sha("build/rv32/vgc/proof/Linked.lean"),
        "reference_cases_sha256":sha(OUT/"cases"),"reference_rows":sum(counts.values()),
        "proof_roots":len(regions),"linked_code_bytes":sum(r["bytes"] for r in regions.values()),
        "fresh_kernel_replay":"passed", "mutated_function_rejections":len(regions),
        "scope":"exact function entries to return in the modeled ISA, on admissible inputs",
        "source_sha256":{n:sha(n) for n in sorted(deps)},
        "regions":regions,
    }
    (OUT/"evidence.json").write_text(json.dumps(report,indent=2)+"\n")
    print(f"Recorded {len(regions)} executable proofs and {sum(counts.values())} comparison rows")

if __name__=="__main__":
    main()
