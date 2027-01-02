#!/usr/bin/env bash
# Compile the two pinned LeanExe files and every theorem afresh. No Lake
# cache, fast imports or precompiled project dependencies in the search path.
set -euo pipefail
lx=${LEANEXE_DIR:-.lake/packages/leanexe}
revision=390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34
[[ $(git -C "$lx" rev-parse HEAD) == "$revision" ]]
[[ $(lean --version) == "Lean (version 4.36.0,"* ]]
out="$PWD/build/rv32"
export LEAN_PATH="$out"
mkdir -p "$out"/{LeanExe/RV32,Horizon,rv32}
check() {
  lean -j2 -s 65536 -o "$out/$1.olean" "${2:-$1.lean}"
}
(
  cd "$lx"
  for name in LeanExe/Base LeanExe/RV32/Machine; do
    git show "$revision:$name.lean" | cmp - "$name.lean"
    check "$name"
  done
)
check Horizon/Better
backend=dwell
if [[ ${GLIDE_P4:-} == 1 ]]; then backend=glide; fi
python3 -B runtime/catalog.py check core build/core/$backend/p4/panel.ino.bin
python3 -B rv32/link.py
check rv32/Steps
check rv32/Linked "$out/rv32/Linked.lean"
for name in Words Memory Paths Effects Correct Entry History Boundary Bytes Image; do
  check "rv32/$name"
done
python3 -B rv32/reject.py
lean -s 65536 --run rv32/Replay.lean >"$out/frames"
if [[ $backend == glide ]]; then
  for name in Equations Rules Wind Costs Point FileCore Files Blocks Termination Scan ScanProof LoopFile More QuantProof Root Nearest TileProof Choice Latches Filters Scaling; do
    check "rv32/glide/$name"
  done
  check rv32/glide/Linked "$out/rv32/glide/Linked.lean"
  check rv32/glide/Traces
  for name in Range Energy Radial Paths; do check "Horizon/$name"; done
  check rv32/glide/Reference
  for name in Chain Route Accuracy Binary Flight Physical Coverage Selection Watch Dispatch Panel Envelope Sites Bridge ScanBridge TerrainSpec ChoiceSpec GridProof Ground NotifySpec FlightSpec Instrument Interpret; do
    check "rv32/glide/$name"
  done
  check rv32/glide/Calls "$out/rv32/glide/Calls.lean"
  check rv32/glide/Notify "$out/rv32/glide/Notify.lean"
  check rv32/glide/FlightRun "$out/rv32/glide/FlightRun.lean"
  for name in GridRun RayRun FieldRun RankRun ChooseRun; do
    check "rv32/glide/$name" "$out/rv32/glide/$name.lean"
  done
  check rv32/glide/Survey
  check rv32/glide/Ballot
  check rv32/glide/Performance
  check rv32/glide/Delivery
  python3 -B rv32/glide/board.py
  check rv32/glide/Board "$out/rv32/glide/Board.lean"
  check rv32/glide/Through
  for name in Trip TileChain RouteError Batch Observation Series; do check "rv32/glide/$name"; done
  check rv32/glide/Wire
  check rv32/glide/Ports "$out/rv32/glide/Ports.lean"
  for name in Channel Octets Atomic Target Admission Screen RankCall Packet Ends Rows Fill Origin Supply PortReplay; do
    check "rv32/glide/$name"
  done
  python3 -B rv32/glide/windows.py
  check rv32/glide/Mixed
  for name in Windows Pins; do check "rv32/glide/$name" "$out/rv32/glide/$name.lean"; done
  for name in BallotGate TargetGate Joined Owners Reader Receive Payload Exchange Prepare Held Update Relay Copy; do
    check "rv32/glide/$name"
  done
  python3 -B rv32/glide/scatter.py
  check rv32/glide/Scatter "$out/rv32/glide/Scatter.lean"
  check rv32/glide/Capture
  check rv32/glide/Score
  check rv32/glide/RelayReplay
  check rv32/glide/Flow
  python3 -B rv32/glide/continuity.py
  check rv32/glide/Regions "$out/rv32/glide/Regions.lean"
  for name in Epilogue Stack Frame ThroughCopy Append ReturnReplay Timer Remember Corridor Barrier Seconds Arrival Transit Connected Reload Cycle Linkage Lookup SearchRun Display Ingress Issued History Sampled FullUpdate PanelReplay; do
    check "rv32/glide/$name"
  done
  for name in Double GeoMachine GeoRound GeoModel GeoImage GeoOps GeoLoad GeoSub GeoSpill GeoAxis GeoBranch GeoRoute GeoSelect GeoUpdate GeoReplay; do
    check "rv32/glide/$name"
  done
  for name in ListedMachine ListedStart ListedRows ListedFind ListedSelect ListedRun GuardMachine GuardImage GuardTest GuardLoad GuardAccept GuardBind GuardResult Resume CommitMachine CommitOps CommitTimer CommitResult CommitLink ClampFloat ClampMachine ClampArgs ClampLink ClampBridge SpanDecode SpanCPU SpanCheck SpanRegs SpanSafe SpanRun SpanCase SpanAttach SpanRetain FP32Grid FP32Round FP32Ops FP32Bounds WorkerTimeMachine WorkerTimeProof WorkerTimeResult WorkerTimeEnd WorkerTimeReplay WorkerReturnMachine WorkerReturnReady WorkerReturnProof WorkerTimeReturn WorkerTimeCopy WorkerReturnReplay PathReturnMachine PathReturnProof PathFlight WorkerPathCall FlightTimeCopy FlightTimeReplay ScoreABI WorkerScoreMachine WorkerScoreArgs WorkerScoreTail WorkerScoreZero WorkerScoreResult WorkerScoreEnd ScoreBoundary SpareReturnMachine SpareReturnReady SpareReturnProof SpareFields SpareBack ScoreSpare FieldScore FieldScorePath PacketTailMachine PacketTailProof PacketTailWords PacketFlight PacketHeadMachine PacketHeadProof PacketHeadStable PacketHeadWords PacketHeadEnd PacketHeadCopy FiniteMachine FiniteNumbers FiniteRun FiniteResult ScoreSpareReplay FieldScoreReplay PacketFlightReplay PacketHeadReplay FiniteReplay Actual ScreenUpdate ListedReplay GuardReplay CommitReplay ClampReplay SpanReplay SweepReplay; do
    check "rv32/glide/$name"
  done
  rm -f "$out/glide-axioms.tsv"
  GLIDE_AUDIT_REPORT="$out/glide-axioms.tsv" check rv32/glide/Audit
  test -s "$out/glide-axioms.tsv"
  python3 -B rv32/glide/reject.py
  python3 -B rv32/glide/faults.py
  python3 -B rv32/glide/score_faults.py
  python3 -B rv32/glide/continuity_faults.py
fi
