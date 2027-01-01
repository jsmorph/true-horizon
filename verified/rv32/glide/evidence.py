"""Record identities after the Make target has checked the images and replayed calls."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path
from struct import pack


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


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
views = {(a, n): None for _, a, n, _ in ranges}
link["image"](windows=views)
windows = {name: dict(address=hex(a), bytes=n, little_endian=views[a, n].hex(),
                      sha256=sha256(views[a, n]).hexdigest(),
                      theorems=["GlideRV.Bridge.Glue."+thm for thm in proofs])
           for name, a, n, proofs in ranges}
joined, rejected = run_path("rv32/glide/transport.py")["verify"]()
data = dict(target="core-p4-glide", lean="4.36.0",
            leanexe="390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34",
            wamr="47c7c85ac21f240a878026af603e032065d183fb",
            elf_sha256=digest(app / "panel.ino.elf"), app_sha256=digest(app / "panel.ino.bin"),
            model_sha256=digest(out / "rv32/glide/Machine.lean"),
            wasm_catalog_sha256=digest("runtime/modules.sha256"),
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
                                 "Copy", "Capture", "Score", "RelayReplay")},
            calls_sha256=digest(out / "calls"), frames_sha256=digest(out / "frames"),
            staged_sha256={file: digest(app.parent / "firmware/panel" / file)
                           for file in ("Glide.h", "GlideScreen.h", "Terrain.h", "Kernel.h", "Notify.h", "Sample.h", "Glide.S", "Transfer.h", "Transfer.S")},
            direct_calls=callsites, caller_windows=windows,
            traces=["GlideRV." + name for name in
                    ("Bridge.Glue.Score.listed_score", "Bridge.Glue.Score.destination_score", "Bridge.Glue.Score.trip_store",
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
(out / "glide-evidence.json").write_text(json.dumps(data, indent=2) + "\n")
print("Recorded the checked regions in build/rv32/glide-evidence.json")
