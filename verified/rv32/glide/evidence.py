"""Record identities after the Make target has checked the images and replayed calls."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from runpy import run_path
from struct import pack


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def audit_report(out, required):
    # Consume the names and actual dependencies emitted by Lean. The
    # independent declaration list also rejects stale or partial reports.
    source = Path("rv32/glide/Audit.lean").read_text()
    roots = source.split("let names :=", 1)[1].split("let mut report", 1)[0]
    expected = ["GlideRV."+name for name in re.findall(r"``([A-Za-z0-9_.]+)", roots)]
    grouped, seen = {}, []
    for line in (out / "glide-axioms.tsv").read_text().splitlines():
        thm, kind, values = line.split("\t")
        if kind not in ("theorem", "definition"):
            raise ValueError(f"unexpected declaration type for {thm}")
        deps = tuple(sorted(values.split(","))) if values else ()
        if set(deps) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"unexpected axiom under {thm}")
        grouped.setdefault((kind, deps), []).append(thm)
        seen.append(thm)
    if not seen or seen != expected or len(set(seen)) != len(seen):
        raise ValueError("missing, repeated or stale audit roots")
    missing = sorted(required-set(seen))
    if missing:
        raise ValueError(f"unaudited caller or trace claims {missing}")
    return dict(count=len(seen), groups=[dict(kind=kind, axioms=list(deps), names=sorted(names))
                                        for (kind, deps), names in sorted(grouped.items())])


def record(addr, code, theorem, count):
    return dict(theorem=theorem, address=hex(addr), bytes=len(code),
                sha256=sha256(code).hexdigest(), little_endian=code.hex(), replay_calls=count)


link = run_path("rv32/link.py")
app, blocks, controllers = link["app"], {}, {}
_, start, _, words = link["image"](blocks, controllers)
out = Path("build/rv32")
calls = Counter(row.split()[0] for row in (out / "calls").read_text().splitlines())
packets = {s: calls.pop(s, 0) for s in ("grid", "ray", "field", "rank", "choose", "publish", "take", "target", "fill")}
link["require"](all(packets.values()), "missing caller replays")
flights = calls.pop("flight", 0)
link["require"](flights > 0, "missing flight replays")
frames = calls.pop("notify", 0)
link["require"](frames > 0, "missing notify replays")
link["require"](set(calls) == set(blocks) and len(blocks) == len(link["leaves"]), "incomplete call corpus")
frame_count = len((out / "frames").read_text().splitlines())
regions = {f"glide_{name}": record(addr, code, f"GlideRV.{name}_file", calls[name])
           for name, (addr, code) in blocks.items()}
regions["dispatch"] = record(start-52, pack("<66I", *words), "Dwell.exact_image", frame_count)
targets = {int(entry["address"], 16): name for name, entry in regions.items()}
targets.update({addr: "horizon_"+name for name, (addr, _) in controllers.items()})
sites = run_path("rv32/glide/calls.py")["locate"](app, targets)
callsites = [dict(pc=hex(pc), target=name, caller=caller, little_endian=pack("<Q" if insn >> 32 else "<I", insn).hex(),
                  theorem=f"GlideRV.site_{pc}_good") for pc, (name, caller, insn) in sites.items()]
addr, code = controllers["notify"]
jump = [pc for pc,(name,caller,_) in sites.items() if caller == "horizon_notify" and name == "dispatch"]
link["require"](len(jump) == 1, "expected one dispatch call")
covered = jump[0]+4-addr
link["require"](0 < covered <= len(code), "invalid notify range")
regions["horizon_notify"] = dict(record(addr, code[:covered], "GlideRV.Bridge.through_image", frames),
    symbol_bytes=len(code), excluded_return_bytes=len(code)-covered, dispatch_jal=hex(jump[0]),
    steps_to_dispatch=covered//4+sum(len(blocks[name[6:]][1])//4 for name, caller, _ in sites.values()
        if caller == "horizon_notify" and name.startswith("glide_")),
    end="selected dispatch continuation before output", controller_proof_sha256=digest(out / "rv32/glide/Notify.lean"),
    dispatcher_proof_sha256=digest(out / "rv32/glide/Board.lean"))
addr, code = controllers["flight"]
regions["horizon_flight"] = dict(record(addr, code, "GlideRV.Bridge.Aircraft.solution_image", flights),
    steps_to_return=len(code)//4+sum(len(blocks[name[6:]][1])//4 for name, caller, _ in sites.values()
        if caller == "horizon_flight" and name.startswith("glide_")),
    end="return to saved address", controller_proof_sha256=digest(out / "rv32/glide/FlightRun.lean"))
for name, theorem in [("grid", "grid_image"), ("ray", "reach_image"), ("field", "clearance_image"),
                      ("rank", "ranking_image"), ("choose", "selection_image")]:
    addr, code = controllers[name]
    regions["horizon_"+name] = dict(record(addr, code, "GlideRV.Bridge."+theorem, packets[name]),
        end="return to saved address", controller_proof_sha256=digest(out / f"rv32/glide/{name.title()}Run.lean"))
for name, theorem in [("publish", "publish_image"), ("take", "take_image"),
                      ("target", "Target.target_image"), ("fill", "Fill.fill_image")]:
    addr, code = controllers[name]
    regions["horizon_"+name] = dict(record(addr, code, "GlideRV.Bridge."+theorem, packets[name]),
        end="return to saved address", controller_proof_sha256=digest(out / "rv32/glide/Ports.lean"))
regions["horizon_take"]["empty_poll"] = "GlideRV.Bridge.poll_image"
link["require"](sites[controllers["fill"][0]+300][:2] == ("horizon_rank", "horizon_fill"),
                "missing nested rank")
# Record the caller bytes separately. These windows include JALs which
# are also listed in direct_calls. Alternatives describe different paths.
def calls_to(symbol):
    return [pc for pc, (name, _, _) in sites.items() if name == "horizon_"+symbol]


first, second = calls_to("fill")
local, worker = calls_to("publish")
reader, = calls_to("take")
watched, = calls_to("target")
ranges = [
    ("primary", first-22, 22+14, ["prepare_image", "held_ballot"]),
    ("alternate", second-38, 38+14, ["prepare_image", "held_ballot"]),
    ("watched", watched-6, 6+16, ["watch_args", "held_target"]),
    ("post_local", local, 8, ["producer_image", "post_payload"]),
    ("post_worker", worker, 16, ["producer_image", "post_payload"]),
    ("read", reader-8, 8+42, ["empty_image", "exchange_image"]),
]
for name, a, size in run_path("rv32/glide/scatter.py")["WINDOWS"]:
    ranges.append(("copy_"+name.lower(), a, size, ["Work."+name+".copy_image", "Work.Stored.result"]))
for name, a, size in run_path("rv32/glide/score_faults.py")["WINDOWS"]:
    ranges.append((name, a, size, ["Score.images", "Score.control", "Score.trip_store"]))
for name, a, end in run_path("rv32/glide/continuity.py")["RANGES"]:
    if name in {"leaveSpare", "backToJudge", "speed", "finiteTime", "infiniteTime", "leaveJudge"}:
        claims = ["return_code", "through_copy"]
    elif name.endswith("Read"):
        claims = ["read_code", "reload_image", "initial_image"]
        if a == 0x4010412c:
            claims.extend(["Resume.linked", "Resume.executed"])
    elif name.endswith(("Save", "Timer")):
        claims = ["timer_code", "remember_image", "Commit.linked", "Commit.refinement"]
    elif name == "seconds":
        claims = ["seconds_code", "time_rule", "arrival_image", "transit_image", "Clamp.linked",
                  "Clamp.exact_clamp", "Clamp.setup", "Clamp.complete", "Clamp.bridge", "Span.attached"]
    else:
        claims = ["graph_image", "corridor_image", "transit_image", "Span.linked", "Span.complete",
                  "Span.inconsistent", "Span.attached", "Span.retained", "screen_update"]
    ranges.append(("flow_"+name, a, end-a, ["Flow."+x for x in claims]))
ranges.extend([
    ("flight_packet_tail", 0x4001e5be, 38, ["Flow.PacketTail.linked", "Flow.PacketTail.complete",
        "Flow.PacketTail.packet_word", "Flow.PacketTail.packet_to_copy"]),
    ("flight_packet_head", 0x4001e598, 38, ["Flow.PacketHead.linked", "Flow.PacketHead.head_to_tail",
        "Flow.PacketHead.head_to_copy"]),
    ("field_score", 0x40104dc2, 78, ["Flow.WorkerScore.linked", "ScoreABI.subtract_bias", "Flow.WorkerScore.score_zero",
        "Flow.WorkerScore.score_nonzero", "Flow.SpareReturn.field_to_second_path"]),
    ("field_score_tail", 0x40104bbc, 18, ["Flow.WorkerScore.linked", "Flow.WorkerScore.score_zero",
        "Flow.WorkerScore.score_nonzero"]),
    ("spare_return", 0x40104bce, 28, ["Flow.SpareReturn.linked", "Flow.SpareReturn.complete",
        "Flow.SpareReturn.field_result", "Flow.SpareReturn.return_to_path"]),
    ("spare_back", 0x40105084, 2, ["Flow.SpareReturn.back_linked", "Flow.SpareReturn.return_to_path"]),
    ("finite_helper", 0x4000b208, 26, ["Flow.Finite.linked", "Flow.Finite.compare", "Flow.Finite.complete"]),
    ("worker_return", 0x40105014, 40, ["Flow.WorkerReturn.linked", "Flow.WorkerReturn.complete",
                                      "Flow.WorkerReturn.time_and_return", "Flow.WorkerReturn.through_time_copy"]),
    ("path_return", 0x4001e44c, 30, ["Flow.PathReturn.linked", "Flow.PathReturn.common_return",
                                      "Flow.PathReturn.flight_return", "Flow.PathReturn.flight_to_copy"]),
    ("path_return_tail", 0x4001e5e4, 6, ["Flow.PathReturn.linked", "Flow.PathReturn.accepted_return"]),
    ("path_call", 0x40104fd4, 12, ["Flow.PathCall.linked", "Flow.PathCall.complete"]),
    ("worker_time", 0x40104fe0, 52, ["Flow.WorkerTime.linked", "Flow.WorkerTime.complete", "Flow.WorkerTime.speed_gate"]),
    ("worker_time_no_speed", 0x4010504e, 10, ["Flow.WorkerTime.linked", "Flow.WorkerTime.complete"]),
    ("target_coordinates", 0x40104064, 134, ["Flow.Geo.linked", "Flow.Geo.axis", "Flow.Geo.route",
                                              "Flow.Geo.Checkpoint.selection", "Flow.Geo.update"]),
    ("target_presence", 0x40104064, 8, ["Flow.shortcuts_code", "Flow.absent_image"]),
    ("target_latitude", 0x401040ae, 4, ["Flow.shortcuts_code", "Flow.latitude_image"]),
    ("target_fork", 0x401040e2, 8, ["Flow.lookup_code"]),
    ("target_search", 0x4010432e, 60, ["Flow.lookup_code", "Flow.search_image", "Flow.thirteenth",
                                        "Flow.Listed.linked", "Flow.Listed.find", "Flow.Listed.overrun"]),
    ("target_display", 0x401040ea, 66, ["Flow.guard_code", "Flow.linked_limit", "Flow.entry_image",
                                        "Flow.Guard.linked", "Flow.Guard.display", "Flow.screen_image"]),
    ("target_absent", 0x401043d8, 8, ["Flow.lookup_code", "Flow.Guard.clear"]),
])
views = {(a, n): None for _, a, n, _ in ranges}
link["image"](windows=views)
windows = {name: dict(address=hex(a), bytes=n, little_endian=views[a, n].hex(),
                      sha256=sha256(views[a, n]).hexdigest(),
                      theorems=["GlideRV.Bridge.Glue."+thm for thm in proofs])
           for name, a, n, proofs in ranges}
# The seconds constant lives in the non-executable segment. Keep the
# code extractor strict, and independently check both data views here.
faults = run_path("rv32/glide/continuity_faults.py")
cap_address = 0x401e1120
for ext in ("bin", "elf"):
    blob = (app / ("panel.ino."+ext)).read_bytes()
    pos = faults["offset"](blob, ext, 0x401e0270, 8)
    threshold = blob[pos:pos+8]
    link["require"](threshold == pack("<d", 1e-4), "changed coordinate limit")
    pos = faults["offset"](blob, ext, cap_address, 4)
    cap = blob[pos:pos+4]
    link["require"](cap == pack("<f", 240), "changed seconds cap")
    pos = faults["offset"](blob, ext, 0x401e0d0c, 4)
    floor = blob[pos:pos+4]
    link["require"](floor == pack("<f", -90000), "changed screen threshold")
worker_literals = []
for address, expected in [(0x401e0ae4, 10.), (0x401e08c8, 1.),
                          (0x401e0cd4, 3600.), (0x401e0928, float("inf"))]:
    literal = pack("<f", expected)
    for ext in ("bin", "elf"):
        blob = (app / ("panel.ino."+ext)).read_bytes()
        pos = faults["offset"](blob, ext, address, 4)
        link["require"](blob[pos:pos+4] == literal, "changed worker time literal")
    worker_literals.append(dict(address=hex(address), little_endian=literal.hex(),
                              theorem="GlideRV.Bridge.Glue.Flow.WorkerTime.linked"))
fp32_cases = out / "fp32-cases"
link["require"](len(fp32_cases.read_text().splitlines()) == 5777, "missing worker time corpus")
score_literals = []
for address, word, theorem in [
    (0x401e0ae8, 0x44fa0000, "WorkerScore.linked"),
    (0x401e0a10, 0x447a0000, "WorkerScore.linked"),
    (0x401e0d04, 0xc7c34f80, "WorkerScore.linked"),
    (0x401e08ac, 0x7f7fffff, "Finite.linked"),
]:
    literal = pack("<I", word)
    for ext in ("bin", "elf"):
        blob = (app / ("panel.ino."+ext)).read_bytes()
        pos = faults["offset"](blob, ext, address, 4)
        link["require"](blob[pos:pos+4] == literal, "changed score or finite literal")
    score_literals.append(dict(address=hex(address), little_endian=literal.hex(),
                               theorem="GlideRV.Bridge.Glue.Flow."+theorem))
score_cases, finite_cases = out / "score-cases", out / "finite-cases"
link["require"](len(score_cases.read_text().splitlines()) == 4496, "missing score corpus")
link["require"](len(finite_cases.read_text().splitlines()) == 4120, "missing finite corpus")
joined, rejected = run_path("rv32/glide/transport.py")["verify"]()
data = dict(target="core-p4-glide", lean="4.36.0",
            leanexe="390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34",
            wamr="47c7c85ac21f240a878026af603e032065d183fb",
            elf_sha256=digest(app / "panel.ino.elf"), app_sha256=digest(app / "panel.ino.bin"),
            checker_sha256={path: digest(path) for path in (
                "rv32/glide/Compare.cpp", "rv32/glide/FP32Compare.cpp", "rv32/glide/ScoreCompare.cpp", "rv32/glide/FiniteCompare.cpp", "Makefile", "rv32/glide/GeoCases.h", "rv32/glide/recheck.py",
                "rv32/check.sh", "rv32/link.py", "rv32/glide/model.py", "rv32/glide/continuity.py",
                "rv32/glide/continuity_faults.py", "rv32/glide/score_faults.py", "rv32/glide/faults.py",
                "rv32/glide/reject.py", "rv32/glide/transport.py", "rv32/glide/evidence.py")},
            model_sha256=digest(out / "rv32/glide/Machine.lean"),
            wasm_catalog_sha256=digest("runtime/modules.sha256"),
            flow_windows_sha256=digest(out / "rv32/glide/Regions.lean"),
            coordinate_limit=dict(address="0x401e0270", little_endian=threshold.hex(),
                                  theorem="GlideRV.Bridge.Glue.Flow.Geo.linked"),
            screen_threshold=dict(address="0x401e0d0c", little_endian=floor.hex(),
                                  theorem="GlideRV.Bridge.Glue.Flow.guard_code"),
            seconds_cap=dict(address=hex(cap_address), little_endian=cap.hex(),
                             theorem="GlideRV.Bridge.Glue.Flow.seconds_code"),
            worker_time_literals=worker_literals,
            worker_time_copy=dict(traces=1456, denied_restore_mappings=221,
                                  wamr_flight_packets=125, native_to_copy_traces=750),
            worker_time_reference=dict(rows=5777, traces=11554, denied_mappings=492,
                                       sha256=digest(fp32_cases)),
            score_finite_literals=score_literals,
            score_reference=dict(rows=4496, denied_mappings=20, wamr_field_packets=149,
                                 zero_score_packets=10, sha256=digest(score_cases)),
            packet_reference=dict(wamr_flight_packets=125, tail_traces=750, head_traces=750),
            finite_reference=dict(rows=4120, traces=131840, denied_mappings=64, sha256=digest(finite_cases)),
            copy_windows_sha256=digest(out / "rv32/glide/Scatter.lean"),
            owner_windows_sha256=digest(out / "rv32/glide/Pins.lean"),
            caller_windows_sha256=digest(out / "rv32/glide/Windows.lean"),
            joined_observations=joined, rejected_transfers=rejected,
            composition_sha256={name: digest(f"rv32/glide/{name}.lean") for name in
                                ("Trip", "TileChain", "RouteError", "Batch", "Observation", "Series", "Audit",
                                 "Wire", "Channel", "Atomic", "Target", "Admission", "Screen", "RankCall", "Packet",
                                 "Ends", "Rows", "Fill", "Origin", "Supply", "Mixed", "BallotGate",
                                 "TargetGate", "Octets", "Joined", "PortReplay", "Owners", "Reader",
                                 "Receive", "Payload", "Exchange", "Prepare", "Held", "Update", "Relay",
                                 "Copy", "Capture", "Score", "RelayReplay", "Flow", "Epilogue", "Stack", "Frame",
                                 "ThroughCopy", "Append", "Linkage", "Lookup", "SearchRun", "Display", "Ingress", "ReturnReplay", "Timer", "Remember", "Corridor", "Barrier",
                                 "Seconds", "Arrival", "Transit", "Connected", "Reload", "Cycle",
                                 "Double", "GeoMachine", "GeoRound", "GeoModel", "GeoImage", "GeoOps",
                                 "GeoLoad", "GeoSub", "GeoSpill", "GeoAxis", "GeoBranch", "GeoRoute",
                                 "GeoSelect", "GeoUpdate", "GeoReplay",
                                 "ListedMachine", "ListedStart", "ListedRows", "ListedFind", "ListedSelect", "ListedRun",
                                 "GuardMachine", "GuardImage", "GuardTest", "GuardLoad", "GuardAccept", "GuardBind",
                                 "GuardResult", "Resume", "Actual", "ScreenUpdate", "ListedReplay", "GuardReplay",
                                 "CommitMachine", "CommitOps", "CommitTimer", "CommitResult", "CommitLink", "CommitReplay",
                                 "ClampFloat", "ClampMachine", "ClampArgs", "ClampLink", "ClampBridge", "ClampReplay",
                                 "SpanDecode", "SpanCPU", "SpanCheck", "SpanRegs", "SpanSafe", "SpanRun",
                                 "SpanCase", "SpanAttach", "SpanRetain", "SpanReplay",
                                 "FP32Grid", "FP32Round", "FP32Ops", "FP32Bounds",
                                 "WorkerTimeMachine", "WorkerTimeProof", "WorkerTimeResult", "WorkerTimeEnd", "WorkerTimeReplay",
                                 "WorkerReturnMachine", "WorkerReturnReady", "WorkerReturnProof", "WorkerTimeReturn",
                                 "WorkerTimeCopy", "WorkerReturnReplay", "PathReturnMachine", "PathReturnProof",
                                 "PathFlight", "WorkerPathCall", "FlightTimeCopy", "FlightTimeReplay",
                                 "ScoreABI", "WorkerScoreMachine", "WorkerScoreArgs", "WorkerScoreTail", "WorkerScoreZero",
                                 "WorkerScoreResult", "WorkerScoreEnd", "ScoreBoundary", "SpareReturnMachine", "SpareReturnReady",
                                 "SpareReturnProof", "SpareFields", "SpareBack", "ScoreSpare", "FieldScore",
                                 "FieldScorePath", "PacketTailMachine", "PacketTailProof", "PacketTailWords", "PacketFlight",
                                 "PacketHeadMachine", "PacketHeadProof", "PacketHeadStable", "PacketHeadWords", "PacketHeadEnd",
                                 "PacketHeadCopy", "FiniteMachine", "FiniteNumbers", "FiniteRun", "FiniteResult",
                                 "ScoreSpareReplay", "FieldScoreReplay", "PacketFlightReplay", "PacketHeadReplay", "FiniteReplay",
                                 "Issued", "History", "Sampled", "FullUpdate", "PanelReplay", "SweepReplay", "Replay")},
            calls_sha256=digest(out / "calls"), frames_sha256=digest(out / "frames"),
            staged_sha256={file: digest(app.parent / "firmware/panel" / file)
                           for file in ("Glide.h", "GlideScreen.h", "Terrain.h", "Kernel.h", "Notify.h", "Sample.h", "Glide.S", "Transfer.h", "Transfer.S")},
            direct_calls=callsites, caller_windows=windows,
            traces=["GlideRV." + name for name in
                    ("Bridge.Glue.Flow.PacketHead.head_to_copy", "Bridge.Glue.Flow.PacketTail.packet_to_copy",
                     "Bridge.Glue.Flow.SpareReturn.field_to_second_path", "Bridge.Glue.Flow.SpareReturn.field_to_score",
                     "Bridge.Glue.Flow.WorkerScore.lower_boundary", "Bridge.Glue.Flow.WorkerScore.upper_boundary",
                     "Bridge.Glue.ScoreABI.subtract_bias", "Bridge.Glue.Flow.Finite.complete",
                     "Bridge.Glue.Flow.PathReturn.flight_to_copy", "Bridge.Glue.Flow.PathReturn.flight_return",
                     "Bridge.Glue.Flow.WorkerReturn.through_time_copy", "Bridge.Glue.Flow.WorkerReturn.time_and_return",
                     "Bridge.Glue.Flow.PathCall.complete", "Bridge.Glue.Flow.FP32.optimal", "Bridge.Glue.Flow.FP32.ground_speed",
                     "Bridge.Glue.Flow.WorkerTime.complete", "Bridge.Glue.Flow.WorkerTime.speed_gate",
                     "Bridge.Glue.Flow.Commit.handoff", "Bridge.Glue.Flow.screen_update", "Bridge.Glue.Flow.screen_image",
                     "Bridge.Glue.Flow.Listed.select", "Bridge.Glue.Flow.Guard.delivered",
                     "Bridge.Glue.Flow.Resume.executed", "Bridge.Glue.Flow.Geo.model_correct", "Bridge.Glue.Flow.Geo.midpoint",
                     "Bridge.Glue.Flow.Geo.decimal_edge", "Bridge.Glue.Flow.Geo.comparison",
                     "Bridge.Glue.Flow.Geo.route", "Bridge.Glue.Flow.Geo.decision", "Bridge.Glue.Flow.Geo.update",
                     "Bridge.Glue.Flow.sampled_update", "Bridge.Glue.Flow.decision_image",
                     "Bridge.Glue.Flow.Scanned.rows", "Bridge.Glue.Flow.History.sources",
                     "Bridge.Glue.Flow.guard_image", "Bridge.Glue.Flow.Guarded.preserve",
                     "Bridge.Glue.Flow.issue", "Bridge.Glue.Flow.Issued.result",
                     "Bridge.Glue.Flow.primary_image", "Bridge.Glue.Flow.ui_image", "Bridge.Glue.Flow.entry_image",
                     "Bridge.Glue.Flow.enter_image", "Bridge.Glue.Flow.absent_image", "Bridge.Glue.Flow.latitude_image", "Bridge.Glue.Flow.search_image", "Bridge.Glue.Flow.thirteenth", "Bridge.Glue.Flow.linked_limit",
                     "Bridge.Glue.Flow.produced", "Bridge.Glue.Flow.Origin.watch", "Bridge.Glue.Work.posted",
                     "Bridge.Glue.Flow.field_frame", "Bridge.Glue.Flow.through_copy", "Bridge.Glue.Flow.remember_image",
                     "Bridge.Glue.Flow.reload_image", "Bridge.Glue.Flow.initial_image", "Bridge.Glue.Flow.Transit.cycle",
                     "Bridge.Glue.Flow.corridor_image", "Bridge.Glue.Flow.arrival_image", "Bridge.Glue.Flow.transit_image",
                     "Bridge.Glue.Flow.Transit.reject", "Bridge.Glue.Flow.Transit.judged",
                     "Bridge.Glue.Score.listed_score", "Bridge.Glue.Score.destination_score", "Bridge.Glue.Score.trip_store",
                     "Bridge.Glue.Work.at_post", "Bridge.Glue.Work.listed_member", "Bridge.Glue.Work.destination",
                     "Bridge.Glue.Work.Listed.copy_image", "Bridge.Glue.Work.Destination.copy_image",
                     "Bridge.Glue.relay_image", "Bridge.Glue.retain_image", "Bridge.Glue.overwrite_image",
                     "Bridge.screen_edge", "Bridge.Glue.update_image", "Bridge.Glue.held_ballot", "Bridge.Glue.held_target", "Bridge.Glue.post_payload", "Bridge.Glue.empty_image", "Bridge.Glue.exchange_image",
                     "Bridge.Glue.Held.packet", "Bridge.Glue.payload_image", "Bridge.Glue.joined_image", "Bridge.Glue.target_gate", "Bridge.Glue.failed",
                     "Bridge.Glue.ballot_image", "Bridge.Glue.Ballot.decision", "Bridge.Fill.supply_image",
                     "Bridge.Fill.offers", "Bridge.Fill.Represents.batch", "Bridge.Fill.fill_image",
                     "Bridge.Fill.rank_call", "Bridge.Fill.gate_rule", "Bridge.Target.target_image",
                     "Channel.initial", "Channel.schedule", "Bridge.publish_image", "Bridge.poll_image",
                     "Bridge.take_image", "Bridge.series_image", "Bridge.cold_series", "Bridge.interval_image", "Bridge.carry_image", "Bridge.fresh_image", "Bridge.tile_image", "Bridge.reachable_tiles", "Bridge.elevation_boundary", "Bridge.all_errors", "Bridge.route_error", "Bridge.path_reach", "Bridge.trip_image", "Bridge.admission_image", "Bridge.batch_image", "Bridge.picked_image",
                     "Bridge.Choose.gate_image", "Bridge.Shared.load", "Bridge.observation_image", "Bridge.ranking_image", "Bridge.selection_image", "Bridge.grid_image", "Bridge.reach_image", "Bridge.clearance_image",
                     "Bridge.Aircraft.flight_image", "Bridge.Aircraft.solution_image", "Bridge.notify_image", "Bridge.next_ready", "Bridge.handoff_image", "Bridge.delivery_image",
                     "Bridge.setup_image", "Bridge.dispatcher", "Bridge.through_image", "transfer", "return_image", "loop_return_image", "ray_image", "minimum_image",
                     "best_image", "planned_image", "field_image", "radial_image", "quant_image",
                     "solve_image", "flight_bound", "components_image", "levels_image",
                     "grid_image", "corner_image", "peak_image", "clearance_image", "gap_image", "progress",
                     "election_image", "no_short_winner", "watch_image", "dispatch_image",
                     "profile_image", "panel_image", "unopposed_image", "cell_envelope",
                     "interval_clearance", "minimum_bound")],
            model_comparisons=["GlideRV." + name + "_reference" for name in
                               ("wind", "costs", "start", "point", "ray", "smooth")], regions=regions)
claims = set(data["traces"]) | {name for item in windows.values() for name in item["theorems"]}
claims.update(item["theorem"] for item in (data["seconds_cap"], data["screen_threshold"], data["coordinate_limit"]))
claims.update(item["theorem"] for item in worker_literals)
data["composition_audit"] = audit_report(out, claims)
(out / "glide-evidence.json").write_text(json.dumps(data, indent=2) + "\n")
print("Recorded the checked regions in build/rv32/glide-evidence.json")
