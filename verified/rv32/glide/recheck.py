"""Replay all glide audit roots with Lean and declared subsets with Nanoda."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
from subprocess import run
from tempfile import TemporaryDirectory

OUT = Path("build/rv32")
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}


# These are explicit targets. A failed run never retries a smaller set.
FOCUS = ["GlideRV.Bridge.Glue.Flow."+name for name in (
    "search_image", "thirteenth", "linked_limit", "enter_image", "absent_image",
    "latitude_image", "guard_code", "shortcuts_code", "lookup_code",
    "Geo.midpoint", "Geo.decimal_edge", "Geo.comparison", "Geo.linked",
    "Geo.model_correct", "Geo.route", "Geo.Checkpoint.selection",
    "Listed.find", "Listed.select", "Listed.overrun", "Listed.Walk.executed",
    "Guard.threshold", "Guard.display", "Guard.delivered", "Resume.executed", "Commit.refinement",
    "Clamp.linked", "Clamp.exact_clamp", "Clamp.setup", "Clamp.complete",
    "Span.registers", "Span.tracked", "Span.quiet", "Span.fixed", "Span.reaches")]


WORKER_FOCUS = ["GlideRV.Bridge.Glue.Flow."+name for name in (
    "FP32.optimal", "FP32.mul_correct", "FP32.div_correct", "FP32.ground_speed",
    "WorkerTime.linked", "WorkerTime.complete")]


RETURN_FOCUS = ["GlideRV.Bridge.Glue.Flow.WorkerReturn."+name for name in (
    "linked", "complete", "time_and_return", "through_time_copy")]


FLIGHT_FOCUS = ["GlideRV.Bridge.Glue.Flow.PathReturn."+name for name in (
    "accepted_return", "flight_return", "flight_to_copy")]


# Additional independently identified proof scopes. Each is reported separately;
# resource failures do not silently fall back to a subset of the requested roots.
FLOW = "GlideRV.Bridge.Glue.Flow."
ADDITIONAL = {
    "nanoda-packet-tail": ([FLOW+x for x in ("PacketTail.linked", "PacketTail.packet_word",
        "PacketTail.complete", "PacketTail.packet_to_copy")], FLOW+"PacketTail.packet_to_copy"),
    "nanoda-packet-head": ([FLOW+x for x in ("PacketHead.linked", "PacketHead.head_to_tail",
        "PacketHead.head_to_copy")], FLOW+"PacketHead.head_to_copy"),
    "nanoda-score": (["GlideRV.Bridge.Glue.ScoreABI.subtract_bias"] + [FLOW+x for x in (
        "WorkerScore.linked", "WorkerScore.score_zero", "WorkerScore.score_nonzero",
        "WorkerScore.lower_boundary", "WorkerScore.upper_boundary")], FLOW+"WorkerScore.score_nonzero"),
    "nanoda-spare-return": ([FLOW+x for x in ("SpareReturn.linked", "SpareReturn.complete",
        "SpareReturn.zero_to_path", "SpareReturn.nonzero_to_path")], FLOW+"SpareReturn.nonzero_to_path"),
    "nanoda-field-score": ([FLOW+x for x in ("SpareReturn.field_to_score", "SpareReturn.field_to_second_path")],
        FLOW+"SpareReturn.field_to_second_path"),
    "nanoda-finite": ([FLOW+x for x in ("Finite.linked", "Finite.compare", "Finite.complete")],
        FLOW+"Finite.complete"),
}


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def roots(record):
    expected = {}
    for group in record["composition_audit"]["groups"]:
        if not set(group["axioms"]) <= PERMITTED:
            raise ValueError("unexpected axiom in audit record")
        for name in group["names"]:
            if name in expected or group["kind"] not in ("definition", "theorem"):
                raise ValueError(f"invalid audit entry {name}")
            expected[name] = (group["kind"], sorted(group["axioms"]))
    order = []
    for line in (OUT / "glide-axioms.tsv").read_text().splitlines():
        name, kind, deps = line.split("\t")
        if expected.pop(name) != (kind, sorted(deps.split(",") if deps else [])):
            raise ValueError(f"stale dependency audit for {name}")
        order.append(name)
    if expected or not order or len(order) != record["composition_audit"]["count"]:
        raise ValueError("incomplete audit")
    return order


def check_export(path, record, wanted):
    # Name references are relative to an earlier entry in the name table.
    # A name appearing as a reference alone is not a checked declaration.
    names, targets = {0: ""}, {}
    for group in record["composition_audit"]["groups"]:
        targets.update(dict.fromkeys(group["names"], group["kind"]))
    targets = {name: targets[name] for name in wanted}
    totals = Counter()
    with path.open("rb") as f:
        metadata = json.loads(next(f))["meta"]
        if metadata["lean"]["version"] != record["lean"]:
            raise ValueError("different Lean version in export")
        for line in f:
            if b'"in":' not in line and not line.startswith((b'{"thm":', b'{"def":', b'{"axiom":')):
                continue
            entry = json.loads(line)
            if "in" in entry:
                part = entry.get("str") or entry["num"]
                item = part["str"] if "str" in part else str(part["i"])
                names[entry["in"]] = (names[part["pre"]]+"."+item).lstrip(".")
                continue
            for tag, kind in (("thm", "theorem"), ("def", "definition"), ("axiom", "axiom")):
                if tag not in entry:
                    continue
                name = names[entry[tag]["name"]]
                if tag == "axiom" and name not in PERMITTED:
                    raise ValueError(f"unexpected exported axiom {name}")
                if name in targets:
                    if targets.pop(name) != kind:
                        raise ValueError(f"wrong declaration kind for {name}")
                    totals[kind] += 1
    if targets:
        raise ValueError(f"missing declarations in export {sorted(targets)}")
    return dict(format=metadata["format"]["version"], roots=dict(totals), sha256=digest(path))


def reject_bad_proof(path, checker, cfg, env, root):
    """Require the type checker to reject exactly one damaged proof term."""
    names, changed = {0: ""}, 0
    broken = path.with_name("broken.ndjson")
    with path.open("rb") as source, broken.open("wb") as out:
        for line in source:
            if b'"in":' in line or line.startswith(b'{"thm":'):
                entry = json.loads(line)
                if "in" in entry:
                    part = entry.get("str") or entry["num"]
                    item = part["str"] if "str" in part else str(part["i"])
                    names[entry["in"]] = (names[part["pre"]]+"."+item).lstrip(".")
                if "thm" in entry and names[entry["thm"]["name"]] == root:
                    thm = entry["thm"]
                    thm["value"] = thm["type"]
                    line = (json.dumps(entry, separators=(",", ":"))+"\n").encode()
                    changed += 1
            out.write(line)
    if changed != 1 or digest(broken) == digest(path):
        raise ValueError("missing or repeated mutation target")
    damaged = json.loads(cfg.read_text())
    damaged["export_file_path"] = str(broken.resolve())
    bad_cfg = cfg.with_name("broken.json")
    bad_cfg.write_text(json.dumps(damaged))
    proc = run([checker, str(bad_cfg)], env=env, capture_output=True, text=True)
    expected = "assertion failed: self.def_eq(u, v)"
    if proc.returncode != 101 or expected not in proc.stderr:
        raise RuntimeError(f"unexpected negative control ({proc.returncode}) {proc.stderr[:300]}")
    return dict(root=root, replacement="type", sha256=digest(broken), rejection=expected)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("checker", choices=["lean", "nanoda", "nanoda-worker-time", "nanoda-worker-return", "nanoda-flight-copy", "nanoda-all", *ADDITIONAL])
    mode = parser.parse_args().checker
    summary = OUT / f"glide-recheck-{mode}.json"
    summary.unlink(missing_ok=True)
    report = OUT / "glide-evidence.json"
    record = json.loads(report.read_text())
    inputs = {f"rv32/glide/{name}.lean": value for name, value in record["composition_sha256"].items()}
    inputs.update(record["checker_sha256"])
    if "worker_time_copy" in record:
        inputs[str(OUT / "calls")] = record["calls_sha256"]
    if "worker_time_reference" in record:
        inputs[str(OUT / "fp32-cases")] = record["worker_time_reference"]["sha256"]
    for corpus, key in (("score-cases", "score_reference"), ("finite-cases", "finite_reference")):
        if key in record:
            inputs[str(OUT / corpus)] = record[key]["sha256"]
    for ext, key in (("elf", "elf_sha256"), ("bin", "app_sha256")):
        inputs[f"build/core/glide/p4/panel.ino.{ext}"] = record[key]
    for path, expected in inputs.items():
        if digest(path) != expected:
            raise ValueError(f"input changed after evidence generation: {path}")
    order = roots(record)
    if mode == "nanoda":
        order = FOCUS
    elif mode == "nanoda-worker-time":
        order = WORKER_FOCUS
    elif mode == "nanoda-worker-return":
        order = RETURN_FOCUS
    elif mode == "nanoda-flight-copy":
        order = FLIGHT_FOCUS
    elif mode in ADDITIONAL:
        order = ADDITIONAL[mode][0]
    env = dict(os.environ, LEAN_PATH=str(OUT.resolve()), RUST_MIN_STACK=str(512*1024*1024))
    # Deep generated terms exceed the usual process stack on Linux.
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < 512*1024*1024:
        resource.setrlimit(resource.RLIMIT_STACK, (512*1024*1024, hard))
    with TemporaryDirectory(dir=OUT) as tmp:
        path = Path(tmp) / "proofs.ndjson"
        with path.open("wb") as out:
            run(["leanexport", "rv32.glide.Audit", "--", *order], env=env, stdout=out, check=True)
        result = check_export(path, record, order)
        if mode == "lean":
            checker = "leanchecker-paranoid"
            run([checker, "--from-export", str(path)], env=env, check=True)
        else:
            checker = "nanoda_bin"
            cfg = Path(tmp) / "config.json"
            cfg.write_text(json.dumps(dict(export_file_path=str(path.resolve()),
                                         permitted_axioms=sorted(PERMITTED), unpermitted_axiom_hard_error=True,
                                         nat_extension=True, string_extension=True, print_success_message=True,
                                         pp_to_stdout=True, pp_declars=[])))
            run([checker, str(cfg)], env=env, check=True)
            if mode in ADDITIONAL:
                result["negative_control"] = reject_bad_proof(path, checker, cfg, env, ADDITIONAL[mode][1])
            if mode == "nanoda-flight-copy":
                result["negative_control"] = reject_bad_proof(path, checker, cfg, env,
                    "GlideRV.Bridge.Glue.Flow.PathReturn.flight_to_copy")
            if mode == "nanoda-worker-return":
                result["negative_control"] = reject_bad_proof(path, checker, cfg, env,
                    "GlideRV.Bridge.Glue.Flow.WorkerReturn.complete")
            if mode in ("nanoda", "nanoda-worker-time"):
                bad = "GlideRV.Bridge.Glue.Flow." + ("Listed.overrun" if mode == "nanoda" else "FP32.optimal")
                result["negative_control"] = reject_bad_proof(path, checker, cfg, env, bad)
        result.update(evidence_sha256=digest(report), checker=checker, permitted_axioms=sorted(PERMITTED),
                      scope=mode, selected=order if mode in ("nanoda", "nanoda-worker-time", "nanoda-worker-return", "nanoda-flight-copy") or mode in ADDITIONAL else "all audited declarations")
        summary.write_text(json.dumps(result, indent=2)+"\n")
        print(summary.read_text(), end="")


if __name__ == "__main__":
    main()
