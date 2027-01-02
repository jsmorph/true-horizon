"""Evidence ledger for integration. The standalone release record is not changed."""
import argparse
import collections
import json
from pathlib import Path
import re
from artifact import ENTRIES, digest, require
from horizon_image import verify_image

OUT=Path("build/vgc")

def filtered():
    source=(OUT/"horizon-calls").read_text().splitlines()
    rows=[row for row in source if row.split() and row.split()[0] in ENTRIES]
    require(set(row.split()[0] for row in rows)==set(ENTRIES),"missing leaf calls")
    (OUT/"horizon-leaves").write_text("\n".join(rows)+"\n")
    print(f"{len(rows)} VGC leaf calls of {len(source)} host records")
    return collections.Counter(row.split()[0] for row in rows),len(source)

def record():
    result=verify_image()
    counts,total=filtered()
    proof=(OUT/"proof.txt").read_text()
    fresh=(OUT/"fresh.txt").read_text()
    linked=(OUT/"horizon-fresh.txt").read_text()
    require("replaying vgc.proof.Linked with --fresh" in fresh,"missing leaf fresh proof replay")
    require("replaying vgc.proof.Horizon with --fresh" in linked,"missing app/call fresh proof replay")
    for n in ENTRIES:
        require(f"'VGC.{n}_file' depends on axioms:" in proof,"missing leaf theorem "+n)
    sites=json.loads((OUT/"horizon-sites.json").read_text())
    require({s["target"] for s in sites}==set(ENTRIES),"missing VGC call entry")
    replay=(OUT/"horizon-replay.txt").read_text()
    require(f"{sum(counts.values())} independent reference rows agree" in replay,"missing machine replay")
    actual={n:int(k) for n,k in re.findall(r"^(\w+): (\d+)$",replay,re.M)}
    require(actual==counts,"reference replay inventory")
    for fn,n in (("sim-replay.txt",6804),("sim-horizon-replay.txt",sum(counts.values()))):
        require(f"{n} interpreter reference rows agree" in (OUT/fn).read_text(),"missing simulator comparisons")
    status=json.loads(next(s.removeprefix("VGC_STATUS ") for s in (OUT/"demo.txt").read_text().splitlines() if s.startswith("VGC_STATUS ")))
    require(status["elf_sha256"]==result["elf_sha256"] and status["calls"]>0 and status["wamr_faults"]==0
            and status["dwell_differences"]==0,"demo failed")
    require("Desktop HTTP controls, actual panel touch and PNG transport passed" in (OUT/"demo-http.txt").read_text(),"missing demo HTTP check")
    screens=Path("build/core/vgc-demo/png")
    names=("01-cruise","02-fields","03-glide","04-out-of-reach","05-map","06-synthetic-terrain","07-flight-model","08-flight-model-engine-idle")
    require(all((screens/(n+".png")).is_file() for n in names),"missing demo screens")
    result.update(
        scope="VGC entry-to-return proofs; actual flash bytes equal ELF; direct call transfers only, not caller-domain or all-Horizon proofs",
        leaf_proof_roots=len(ENTRIES),app_equality_roots=len(ENTRIES),direct_call_roots=len(sites),
        leaf_fresh_kernel_replay="passed",app_call_fresh_kernel_replay="passed",
        host_compare_rows=total,leaf_machine_replay_rows=sum(counts.values()),
        leaf_replay_per_function=dict(counts),host_other_rows=total-sum(counts.values()),
        desktop_interpreter_reference_rows=6804,desktop_interpreter_horizon_rows=sum(counts.values()),
        demo=status,desktop_http_controls="passed",screens={n:digest((screens/(n+".png")).read_bytes()) for n in names},
        direct_sites=sites,
        linked_proof_sha256=digest(Path("build/rv32/vgc/proof/Linked.lean").read_bytes()),
        horizon_proof_sha256=digest(Path("build/rv32/vgc/proof/Horizon.lean").read_bytes()),
        horizon_calls_sha256=digest((OUT/"horizon-calls").read_bytes()),
        horizon_leaves_sha256=digest((OUT/"horizon-leaves").read_bytes()),
    )
    (OUT/"horizon-evidence.json").write_text(json.dumps(result,indent=2)+"\n")
    print(f"Recorded {len(ENTRIES)} linked proofs, {len(sites)} direct transfers, {sum(counts.values())} host leaf rows and {len(names)} screen captures")

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("mode",choices=["filter","record"])
    args=p.parse_args()
    (filtered if args.mode=="filter" else record)()
