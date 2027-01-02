# Verification statements for the ESP32-P4 glide build

**Claim.** For the [recorded application](evidence.json), 29 linked RV32
routines implement the stated discrete equations and transitions.
The [held result proof](ASSEMBLY.md) starts with [intertask publication](PUBLICATION.md)
and derives admission, ranking, table assembly, election and watch inputs.
The [judged update proof](OBSERVATION.md) connects the [flight](PERFORMANCE.md),
[terrain](TERRAIN.md), [selection](SELECTION.md) and [alert](CONTROLLER.md)
controllers. It derives the internal calls and results from linked code.
For a [fully sampled sweep](CONTINUITY.md), the proof derives every listed
score from a flight and terrain execution through publication and use.
Selected C++ paths use projections of the compiled instructions.
The [verification ledger](ASSURANCE.md) identifies the remaining
executable and system requirements for each stage.
External writes, supplied data and scheduling are explicit conditions. The experimental build has no demonstrated operational approval.

| Stage | Proved from executable instructions | External condition or evidence |
| --- | --- | --- |
| Flight and path | [Flight](PERFORMANCE.md) returns exact scaled components, wind, loss and usable height. [Path](Trip.lean) derives the scan inputs from the same memory. | Sensor values, trigonometry, angle and profile selection, pointer identity and byte stability. |
| Error budget | [Route error](RouteError.lean) bounds the returned minimum over arrival and every known sample, even if the limiting row changes. | Same discrete model and sample locations. The supplied input quantization relations must hold. |
| Terrain and reach | [Terrain](TERRAIN.md) proves grid addresses, radial cutoff, loop counts, gap behavior and clearance. [The tile theorem](TileChain.lean) follows four supplied reads to the peak and a reachable profile. | Projection, tile status and retrieval, array acquisition and intervening terrain. |
| Worker | [Two post-judge field copies](WORKER.md) preserve all ten words and update only the intended bytes. A projected instruction model checks the integer score store, both returns and the field time store. | Correct worker inputs, record identity, ROM and path call contracts, saved frame and intervening writes outside these windows. |
| Publication | [Post and take](PUBLICATION.md) cover both producer stores, empty polls, intervening posts, acquisition of the latest pending 960-byte result and retention through later posts. | Single producer and consumer, completed worker payload, platform visibility, memory layout and isolation. |
| Packet and admission | [Assembly](ASSEMBLY.md) derives count, accepted rows, original scores, indices and keys from bytes and checks both paths to the chooser. [The target branch](TargetGate.lean) clears invalid inputs or reaches notification. | Correct held pointers, input state, metadata, field designation and the source of binary32 seconds. |
| Destination | [Coordinates](COORDINATES.md) derives the destination or listed search from the presence byte and both binary64 pairs, including exact tie handling and the final branch. | ROM arithmetic, return and memory contracts, location identity and a sampled destination for a nonzero flag. |
| Compiled caller | [Search and display](SCREEN.md) check the first match, field loads, alternate history reload and both chooser writebacks. [Comparison](COMPARISON.md) executes the intervening caller and preserves the live state. [Watch time](SECONDS.md) covers the seconds clamp and linked quantizer. | Normal completion, separated memory, shadow and clock call footprints, floating semantics and the entry conditions of each segment. |
| Selection and alert | [Judged observations](OBSERVATION.md) link the selected row to its own flight and samples, the shared watch words and dispatch. [Repeated decisions](Series.lean) preserve history and rule out a repeat Better branch for a recorded key. | Route provenance, clock validity and storage between updates. The alternate trace derives the three shared words. The claim ends before peripheral effects. |

**Review guide.** The [component statements](CHAIN.md) give the scan,
terrain, ranking, filter and timer requirements. The equations below cover
the remaining components. The [artifact record](evidence.json) lists both
image digests, each symbol, address, byte count, bytes, theorem and replay
count, 45 caller windows and the individual direct calls. Calls can lie
within a window. Do not add the byte counts as disjoint coverage. A new
link needs a fresh check.

| Review question | Evidence and limit |
| --- | --- |
| Which instructions execute? | [File proofs](Files.lean) and [array proofs](LoopFile.lean) establish byte identity, decoding, termination, register results and preservation for every admissible entry. [Call sites](Sites.lean) prove the direct JAL and AUIPC/JALR targets, return addresses and argument preservation. They do not prove reachability from boot. |
| Which numbers are guaranteed? | [Conversion](Accuracy.lean), [wind components](Physical.lean) and [loss](Flight.lean) give exact integer equations and conditional rational rounding bounds. The physical input and atmospheric models are outside those bounds. |
| What is clear? | [Coverage](Coverage.lean) establishes the sampled-route criterion and missing-data behavior. [Envelope](Envelope.lean) gives sufficient conditions for an intervening interval. No runtime certificate supplies those conditions for real terrain. |
| Which decision is made? | [Selection](Selection.lean), [watch](Watch.lean) and [dispatch](Dispatch.lean) cover the observed calls through the selected branch. [The compiled controller proof](Through.lean) starts with the packet. Earlier C++ scheduling and physical outputs remain outside this claim. |

The separate [linked worker time theorem](WORKER_TIME.md) establishes
the stored seconds from its raw binary32 distance and unsigned ground
speed inputs. [The native flight-to-copy theorem](WORKER_RETURN.md)
now derives the speed and connects the actual return and field copy.
The [flight packet producer](PACKET_HEAD.md) now connects the actual stores to the native flight computation and worker copy, conditional on two explicit libm contracts. [Terrain score and return](SCORE_EXECUTABLE.md) derive the actual score and along-range words from the native field calculation, and the next path call. The nonzero branch depends on a ROM conversion contract. The overarching projected score chain remains open.

## Recorded build

| Evidence | Checked result |
| --- | --- |
| Linked code | 29 native routines, the flight, grid, ray, field, rank and chooser controllers and the alert controller through dispatcher branch selection. The four additional native entries cover publication, take, table assembly and watched input. All 89 identified direct calls are checked in both images. |
| Proof dependencies | [603 theorems and one definition](Audit.lean), the individual file proofs and the dispatcher use only the allowed Lean foundations. |
| Synthetic replay | 15,369 isolated calls, 225 selection packets, 361 terrain packets, 125 complete flight packets, 338 additional packet and publication calls, 247 connected controller frames and 103 separate dispatcher frames. [The host harness](Compare.cpp) exercises the staged headers. |
| Desktop regression | The repository desktop suite covers the baseline firmware. The staged P4 tests above supply separate evidence for the experimental path. |

The replay includes 16 [joined updates](OBSERVATION.md) spanning clock wrap,
a skipped row and a dwell deadline. All 34 deliberate transfer or output
changes failed their designated checks. The recorded evidence includes
hashes of the composition proofs, checker scripts, generated call windows
and both replay inputs. The composition audit groups the 604 declarations
by kind and actual axiom dependencies. Evidence generation fails if a
caller or trace claim is missing from that audit.
The [additional mutation tests](faults.py) change both images at 45
worker, publication, packet and handoff instructions. [Four score mutations](score_faults.py)
must separately fail the projected control proof. [Shared-memory tests](RelayReplay.lean)
cover 120 publication schedules, six empty polls, 26 worker copies and
seven score projections. [Return tests](ReturnReplay.lean) cover 182 projected
returns and 182 broken links. [Paired changes](continuity_faults.py) at 159 further
sites must fail the corresponding proof. [UI tests](PanelReplay.lean)
cover 44 branch schedules and 64 connected decisions. [Sweep tests](SweepReplay.lean)
carry 32 sampled updates from flight to dispatch on one memory image.
The [worker time proof and replay](WORKER_TIME.md) cover both linked branches,
5,777 independent binary32 reference rows, 11,554 linked traces and
492 denied data mappings. [The linked returns and flight-to-copy tests](WORKER_RETURN.md)
add 1,456 linked time/return/copy traces, 221 denied restore mappings,
and 750 connected traces using all 125 WAMR flight packets.
[Packet production](PACKET_HEAD.md) adds 750 tail and 750 head-to-copy
traces over those packets, with poisoned packet inputs. [The score and
return replay](SCORE_EXECUTABLE.md) covers 4,496 host reference rows,
20 denied mappings and 149 WAMR field packets (10 zero-score cases).
The linked finite helper replay covers 4,120 reference words and
131,840 combinations with all five floating exception bits, including
64 denied literal reads. These replays model rather than execute the
unproved library/ROM routines.
The [threaded test](TransferTests.h)
checks complete payloads and eventual receipt of the last of 60,000 posts.

**Additional local checks.** The host harness produced byte-identical
records at `-O2`, at `-O0 -fno-elide-constructors` and at `-O1` with
AddressSanitizer and UndefinedBehaviorSanitizer. The WAMR library itself
was uninstrumented. Process tracing prevented leak checking. The desktop
suite used a writable file in the build directory for the heading test's
`tmpfile` call. These checks concern the host environment only.

## Calculation requirements

**Units.** All inputs are unsigned integers unless marked signed. Distance
`d` is in thousandths of a nautical mile. Height codes are hundredths of a
foot above −65,536 ft. Margin codes are in 1/2,000 ft with zero at
2,000,000,000. Ratio `R` is 100 times the glide ratio, from 400 to 6,000.
A flag is 0 or 1. Ceilings round toward positive infinity.

| Component and file theorem | Input assumptions | Guaranteed result |
| --- | --- | --- |
| G1 · Wind projection · [project_file](Rules.lean) | Signed north and east wind N,E in tenths of a knot, magnitudes ≤5,000. Signed cosine and sine C,S scaled by 10,000, magnitudes ≤10,000. | The signed along and lateral components are NC + ES and EC − NS, each of magnitude ≤100,000,000. |
| G2 · Wind-adjusted loss · [wind_file](Wind.lean) | True speed V ≤3,000. Crosswind magnitude X, proposed forward speed F, headwind H and tailwind T each ≤10,000, all in tenths of a knot. Ratio R as above. | With G = F + T − H, accept exactly when X < V, F² + X² ≤ V² < (F+1)² + X², G > 0 and 50G > V. Return ⌈607612V/(RG)⌉ ft/NM and G. Otherwise return two zeros. |
| G3 · Turn and acceleration · [costs_file](Costs.lean) | Initial speed W and best-glide true speed V in whole knots, W ≤ V ≤300. Absolute turn T ≤180° in whole degrees. Ratio R as above. | Turn loss is ⌈3569TV²/(10000R)⌉ ft. Acceleration loss is ⌈44271(V²−W²)/1000000⌉ ft. The sum is ≤200,000 ft. |
| G4 · Starting altitude · [start_file](Rules.lean) | Height code A ≤20,000,000. Combined loss L ≤200,000 whole feet. | Return A − 100L when representable. Underflow always produces a value above 20,000,000, which the adapter rejects. |
| G5 · Sample clearance · [point_file](Point.lean) | Start and ground codes A,B ≤20,000,000. Rate V ≤50,000 ft/NM, d ≤80,000, dV ≤750,000,000. Reserve Rₐ ≤5,000 whole feet. Field and known flags. | The margin and status are exactly those in the sample rule below, including equality, negative margins and missing coverage. |
| G6 · Limiting location · [fieldScan_file](Chain.lean) | Arrival code and a planned array in the [scan domain](CHAIN.md). | Return the first minimum margin and its location. Arrival wins ties. Any gap gives zero code. |
| G7 · Reach · [rayScan_file](Route.lean) | A planned array in the [scan domain](CHAIN.md). | Return the greatest full-reserve distance before the first blocker or gap. Return zero if none. |
| G8 · Boundary smoothing · [smooth_file](Rules.lean) | Left, center and right reaches L,C,Rᵣ each ≤80,000. | Return min(C, ⌊(L + 2C + Rᵣ)/4⌋). Smoothing cannot enlarge the center reach. |
| G9 · Alternate eligibility · [eligible_file](Rules.lean) | Airport index or 65,535 for none. Alternate and current margin codes, current ≤2,400,000,000. Tight flag. | Return the supplied index only when tight, current ≤100,000 ft, alternate margin ≥0 ft and advantage ≥500 ft. Otherwise return 65,535. |

**G5 sample rule.** In margin units let N = min(d,2000)Rₐ, Q = N at
the field and Q = min(N,600000) en route. Let H = 20A − 2dV. The returned
margin code is 2,000,000,000 + H − 20B − Q. Apply the following tests in order.

1. Unknown coverage gives status 3. Discard the numeric margin.
2. H < 130,272,000 (below −400 ft) or H < 20B + Q gives status 0.
3. H < 20B + N gives status 1. Transit is possible without full reserve.
4. Otherwise status 2 awards reach.

A field uses the signed arrival margin and the minimum route margin.
It does not use the radial −400 ft floor to classify the field. An unknown
arrival is rejected. The adapter skips the interior scan when already
more than 1,500 ft short. Without a terrain store only the arrival estimate
is available. Neither case carries the sampled-route guarantee.

**G10 · Alert dispatch.** [Dwell.exact_image](../Image.lean) covers another
264 bytes from function entry to the selected continuation. Given a valid
clock, candidate, fallback, timer state, stack and memory as specified in
[the dispatcher statement](../README.md), a new candidate starts at age zero.
The same unreported candidate qualifies after 5,000 ms. OutOfReach takes
priority and records a qualifying alternate. Better takes priority over
Shrinking. The proof stops at the chosen branch entry.

**G11–G16 · Publication and input handling.** See [assembly](ASSEMBLY.md)
for the packet and admission requirements, [publication](PUBLICATION.md)
for ownership and atomic exchange and [the observation](OBSERVATION.md)
for the remaining conditions.

**G17–G28 · Worker and compiled caller.** [Worker](WORKER.md) states the
copy, stack and post conditions. [Continuity](CONTINUITY.md) states the
search, timer, seconds and dispatch claims. It includes a malformed-count
counterexample and a display-rounding disagreement.

## Reference agreement and test evidence

[Reference.lean](Reference.lean) and [Route.lean](Route.lean) compare six
operations with the UInt64 Lean definitions that supply the Wasm modules.
G2 combines the forward-root and wind-rate checks. G3 compares the first two
costs. G4 compares acceptance and representable heights. G5 compares status
and the relation `Wasm margin = 800000000000 + 100 × native code`. G7 agrees
with the reference fold on the specified sample labels. G8 compares smoothing.

[Host tests](Compare.cpp) run stock and staged headers on synthetic inputs.
WAMR supplies the shared reference operations including point evaluations,
chooser comparisons and dispatcher transitions. Independent C++ calculations
cover new operations. [Replay](Replay.lean) executes the extracted RV32
words in the model. Counts include host-generated oracle calls. They are
neither a count of live flights nor a proof of WAMR execution. The dispatcher
has a separate 103-frame comparison across all four exits. The [mutation
checks](reject.py) change a destination register in both images for each
routine. Lean rejects the changed encodings and instruction layouts. The
dispatcher check rejects a 5,001 ms deadline.

| Synthetic witness | Stock observation | Staged observation |
| --- | --- | --- |
| 4,000 ft over level terrain, 600 ft/NM, 1,000 ft reserve, 0.05 NM samples | Repeated float additions stop reach at 4.9500008 NM although the stock spare at exactly 5 NM is zero. | 5.000 NM with zero spare. |
| Start 4,256 ft, loss 600 ft/NM, 5 NM, reserve 1,000 ft, elevation 256 + 1/32,768 ft | [Stock host test](Compare.cpp) rounds the subtraction to zero. Exact spare at this loss rate is −1/32,768 ft. | [Field proof](RouteError.lean) gives code 1,999,999,980, or −0.01 ft. The first binary32 step above 256 rounds up to 256.01 ft. |
| Same 4,000 ft case, missing sample at 2 NM, field at 4 NM | Substitution on the radial and omission on the field path give 4.9500008 NM and +600 ft. | Reach stops at 1.950 NM. The field is unjudged. This is a deliberate coverage policy change. |
| Previous sweep batch already partial | Short-circuiting skips the current cleanup call that restores the terrain flag. | One cleanup call. |
| 2,600 ft ridge at 2 NM, field at 4 NM | Test of the staged model only. | The ridge limits the field margin to −100 ft at 2 NM. |
| One airport with an unavailable score | The stock chooser returns index 0. The screen separately checks the margin. | The staged chooser returns −1. [Reproduction](TransferTests.h). |
| Otherwise equal fields, incumbent −1 ft, rival +1 ft | The 250 ft bonus lets the short field win. | Choose the reachable rival immediately. [Theorem](Selection.lean) covers every admitted ranking. |

A test during development found a separate defect in our first fixed-point
filter. Nearest rounding left a repeated −0.0005 ft input at zero indefinitely.
[The regression](DecisionTests.h) requires one short edge and a subsequent
clear. The final filter rounds toward its input. A 120-frame comparison
had no fallback-event differences. Exact alert timing can differ from stock
because the units, trend clipping and rounding are different.

## Remaining assumptions

- Sensor accuracy, aircraft glide model, profile coefficients, true
  airspeed, wind estimate, angles, trigonometry, local projection, data
  freshness and actual terrain coverage require independent validation.
- The host selects fields, acquires samples and handles unavailable
  results. Outside the fully sampled case the host must also establish
  which calculations supplied the admitted scores. [Assembly](ASSEMBLY.md)
  specifies the checked caller windows and their external obligations. A
  filtered current margin above 100,000 ft suppresses alternate qualification.
  Early rejection and no-store estimates are
  outside the combined judged-update theorem. A missing worker buffer
  yields zero radial reach or an unjudged route.
- The [P4 specialization](model.py) of pinned LeanExe permits 32 integer
  registers, halfword jump targets, AUIPC and AMOSWAP.W.AQRL. The
  [mixed-width paths](Mixed.lean) also model six compressed register
  operations and C.LWSP. [Coordinate execution](GeoMachine.lean) adds
  LBU, C.SWSP and two ROM return contracts. [The worker](WORKER.md) and [UI](CONTINUITY.md)
  use separate projections for the indicated segments of compiled C++.
  Trust remains in the machine model,
  kernel, file ingestion, loader, entry mapping, platform memory and actual
  processor. There has been no hardware timing or flight test. The array
  scan reads its entire planned range even after a blocker. Cache traffic,
  the 320,000-byte scratch allocation and scheduling need board measurements.

## Reproduce for a specific build

Use the [P4 prerequisites](../README.md#reproduce) and run from the repository root.

```sh
make -C verified core-p4-glide
make -C verified core-p4-glide-check
```

The first command cross-builds without uploading. The second rechecks the
existing staged build. [The checker](../check.sh) rebuilds the proof modules,
reads the app and ELF separately, and rejects axioms beyond `propext`,
`Classical.choice` and `Quot.sound` in the final theorems. Inspect the generated
file theorems in `verified/build/rv32/rv32/glide/Linked.lean` and call
proofs in the adjacent `Calls.lean`, `Pins.lean`, `Scatter.lean` and `Regions.lean`. Compare
`verified/build/rv32/glide-evidence.json` with the [recorded run](evidence.json).
A new image needs its own checks. Retain its ELF, app and matching report
together for review. The checked-in record contains only the claimed byte ranges and review metadata.

## External proof replay

Rebuild the P4 proofs first. On Linux with the recorded Lean distribution,
run the following commands from the repository root.

```sh
(cd verified && python3 -B rv32/glide/recheck.py lean)
(cd verified && python3 -B rv32/glide/recheck.py nanoda)
(cd verified && python3 -B rv32/glide/recheck.py nanoda-worker-time)
(cd verified && python3 -B rv32/glide/recheck.py nanoda-worker-return)
(cd verified && python3 -B rv32/glide/recheck.py nanoda-flight-copy)
(cd verified && python3 -B rv32/glide/recheck.py nanoda-packet-tail)
(cd verified && python3 -B rv32/glide/recheck.py nanoda-packet-head)
(cd verified && python3 -B rv32/glide/recheck.py nanoda-score)
(cd verified && python3 -B rv32/glide/recheck.py nanoda-spare-return)
(cd verified && python3 -B rv32/glide/recheck.py nanoda-field-score)
(cd verified && python3 -B rv32/glide/recheck.py nanoda-finite)
```

| Check | Scope | Result for the recorded build |
| --- | --- | --- |
| Lean kernel, fresh replay | All 603 theorems and one definition in the composition audit, with their dependencies | A fresh `leanchecker --fresh -v rv32.glide.Audit` replay of the audit module and its imports passed. |
| [Lean kernel, separate export](glide-recheck-lean.json) | The same 604 roots and their dependencies | The first full `leanchecker-paranoid` process was killed while other proof work ran. The isolated retry accepted the complete export. |
| [Nanoda 0.4.17](glide-recheck-nanoda.json) | 34 proofs covering search, entry branches, display, malformed count, coordinate arithmetic, selection, history reload, writeback, seconds setup and the quantizer return, and comparison-stage register, store and branch obligations, with their dependencies | The independent checker accepted 5,776 declarations. The list of 34 roots is fixed in [recheck.py](recheck.py). |
| [Nanoda worker time](glide-recheck-nanoda-worker-time.json) | Six roots covering rounding optimality, finite multiplication and division, the speed gate, byte binding and the complete linked time theorem, with their dependencies | The independent checker accepted 3,685 declarations. The six additional roots are fixed in [recheck.py](recheck.py). |
| [Nanoda worker return](glide-recheck-nanoda-worker-return.json) | Four roots covering the actual judge return and the linked time-to-copy theorem, with their dependencies | The independent checker accepted 4,661 declarations. The roots are fixed in [recheck.py](recheck.py). |
| [Nanoda flight to worker copy](glide-recheck-nanoda-flight-copy.json) | Three roots for the accepted path return and native-flight-to-copy theorems, with their dependencies | The independent checker accepted 6,348 declarations. The roots are fixed in [recheck.py](recheck.py). |
| [Nanoda packet tail](glide-recheck-nanoda-packet-tail.json) | Four roots covering linked tail bytes, exact packet words, complete tail and tail-to-copy | Accepted 6,599 declarations; damaged tail-to-copy proof rejected. |
| [Nanoda packet head](glide-recheck-nanoda-packet-head.json) | Three roots covering linked head bytes, head-to-tail and head-to-copy | Accepted 6,845 declarations; damaged head-to-copy proof rejected. |
| Nanoda score | Six explicitly selected roots for signed conversion, byte binding, both branches and threshold boundaries | Process killed before successful verification; no report or independent claim. |
| Nanoda spare return | Four selected roots for linked epilogue and both score branches into the second path call | Process killed before successful verification; no report or independent claim. |
| Nanoda field score | Two roots for connected field-to-score and second-path proofs | Process killed before successful verification; no report or independent claim. |
| [Nanoda finite helper](glide-recheck-nanoda-finite.json) | Three roots: linked bytes, exact bit predicate, complete helper | Accepted 3,186 declarations; damaged complete-helper proof rejected. |
| Nanoda on the full audit | The same roots as the Lean check | Incomplete. The process was killed in this environment. There is no independent type-checking claim for the complete update. To try the full export use the explicit `nanoda-all` argument. |

All modes verify the recorded image, proof and checker digests against
the build, then check the exported names and kinds. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted. The script sets a
512 MiB stack limit for deeply nested terms. It writes a separate
`verified/build/rv32/glide-recheck-<mode>.json` only on success.

The complete Lean export and seven successful independently scoped Nanoda replay reports name the same evidence digest. The score and spare-return obligations have fresh Lean kernel checks and targeted tests, not a successful independent Nanoda check.
The main Nanoda run also replaces the proof of `Listed.overrun` with its
type in a scratch copy and requires the specific definitional equality
failure recorded in the report. The worker-time run independently damages
`FP32.optimal` in the same way and requires rejection. Trials including the full comparison preservation theorem or Clamp.preserved exceeded the available memory. Larger trials were killed, including runs on
the full audit. Lean4Lean could not read the module header in this
installation and supplies no evidence.

The checks apply to exported proof terms. Trust remains in the mapping
from the two files to the Lean statements, the exporter's correspondence
to those statements and the machine models. No type checker establishes
the suitability of the requirements or the behavior of a physical device.
