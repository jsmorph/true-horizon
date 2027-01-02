# From sampled flight calculations to the glide dispatch branch

**Verification statement.** For the [recorded experimental P4 build](evidence.json),
[screen_update](ScreenUpdate.lean) covers one fully sampled sweep whose
publication the panel acquires. It starts with a zero row count. Every
listed row in the acquired result has a matching flight and terrain
execution with the same integer margin. Its stored seconds also survive
publication. A nonzero destination byte requires a sampled destination.
The [linked coordinate test](COORDINATES.md) derives the choice between
that field and the list from the acquired bytes and original panel state.
Under the conditions below, an accepted watch input reaches the dispatch
continuation with the [judged update guarantees](OBSERVATION.md).
The proof derives the row count, score origins, timer update and retained
watch words. No separate assertion of their values is required.

**Decision rules.** The [branch proof](GeoRoute.lean) supplies the entry
to the [linked search and display proof](SCREEN.md). The program searches the held result or
uses the separate destination. A miss or failed display comparison clears the
judged flag and exits at 0x401039be. On a hit the program prepares the
alternate table and runs the chooser. A watched score outside the inclusive
range 1,800,000,125 through 2,400,000,000 clears the two target inputs
and takes the rejection branch. This last result needs mapped storage.
The accepted branch also needs a valid prior watch state and age below
5,000 ms. Dispatch can suppress an alert.

**Scope.** There are three kinds of evidence. The linked integer calls
execute in the P4 model. The intervening C++ instructions use narrower
models of the registers, memory writes and control transfers identified
below. Replays and mutations test these models. There is no equivalence
proof from a complete ESP32-P4 implementation to these models.

## What the checker establishes

| ID | Requirement | Evidence for this image |
| --- | --- | --- |
| G23 | For a result count of 0–12, find the first matching listed ID. Skip the absent ID 65,535. Distinguish a lookup miss from a destination at offset 920. | [search_image](Display.lean) runs the decoded integer loop from 0x4010432e to 0x401040ea or 0x401043d8, with addresses relative to the held result. [first_match and located](Lookup.lean) specify the first match and prove the offset is legal. [enter_image](Ingress.lean) checks the valid entries listed below. |
| G24 | Read incumbent, challenger and start time from offsets 340, 342, 344 for primary selection and 1244, 1246, 1248 for alternate selection. The alternate exclusion comes from offset 896. | [reload_image](Reload.lean) executes the linked loads and intervening stores in order. [initial_image](Cycle.lean) derives the two matched slots, prior time, current clock and exclusion at the table builder and chooser. |
| G25 | Store the selected ID. Command 0 clears the rival to 65,535. Every other command stores the top ID. Only command 2 replaces the start time with the clock word. | [remember_image](Remember.lean) covers both split writebacks and both halfword truncations. [primary_image and Transit.cycle](Cycle.lean) derive the primary values at the end of writeback and the alternate values at watch setup, including preservation of the original timestamp for every non-reset command. |
| G26 | Keep the held result, updated chooser record and all watch words intact across comparisons and display writes. | [Span.complete, Span.retained](COMPARISON.md) execute the 153 linked instructions from writeback to time setup and prove that the five live registers and all protected bytes survive. The shadow and clock bodies remain external. The 44 distinct paths are exercised by replay. |
| G27 | Read binary32 seconds at field offset 28. Apply the linked minimum with 240 and maximum with positive zero, then round upward to integer seconds. | [Clamp.complete](SECONDS.md) executes both loads, the floating instructions, bit moves, call and linked quantizer. The answer is at most 240 and satisfies the exact ceiling inequalities for the clamped value. Under the modeled floating semantics either NaN sign yields 240, negative infinity yields 0 and positive infinity yields 240. |
| G28 | Use the same return state and held bytes through the watch branch. | [transit_image](Transit.lean) constructs the chooser and watch states. [Transit.reject and Transit.judged](Connected.lean) use those states. [produced and Origin.watch](Linkage.lean) connect a sampled worker score and the actual stored seconds word to the watched record, conditional on the sweep and publication contracts. |
| G29 | Each later sampled calculation must preserve the count and every completed row up to its next copy. | [guard_image and Guarded.preserve](Issued.lean) start at the flight entry and derive the copy count from the earlier count. They use the execution write sets and the address and external write conditions below. |
| G30 | Derive the final count bound and a calculation for every listed row, including excluded rows. | [History.sources](History.lean) follows each copy to the published offset. [Scanned.rows](Sampled.lean) derives the bound of twelve, the sources and the evidence required for all admitted scores. |
| G31 | Deliver this result through an uninterrupted post and take. Retain it during any finite sequence of modeled later posts. Use the matched calculation in the decision. | [sampled_update](FullUpdate.lean) composes the [publication theorem](Capture.lean) with [decision_image](Sampled.lean). It covers either producer site and both selection routes. |
| G32 | Decide destination eligibility from the acquired coordinates, presence and original panel inputs. | [Geo.update](GeoUpdate.lean) derives the entry, comparison sign and selected offset. [Verification statement](COORDINATES.md) gives the exact tie rule, instruction range and ROM conditions. |
| G33 | Apply the binary32 threshold and clear or set the flag. | [Guard.display](GuardResult.lean) executes the linked loads, comparison, both flag stores and the failure jump. |
| G34 | Preserve all ten field words and use the actual register state to reload history. | [Screen execution](SCREEN.md) proves the ten loaded values and exact alternate reload state. [Commit.handoff](CommitLink.lean) supplies the actual stored record to the corridor. |

## Which updates qualify

- The worker starts with zero listed rows in its back slot. Each listed
  field takes the sampled path in [Caller](ThroughCopy.lean). A listed
  append requires space. The separate destination, if sampled, comes last.
  [History](History.lean) specifies the sequence. The theorem does not prove
  that the worker always schedules this sequence. A field that bypasses
  the scan still has the [copy guarantee](WORKER.md).
- Flight and field working memory, including the stack record, must be
  separate from completed rows and the count. The host must preserve that
  prefix when providing samples and between calculations. The floating
  library call and path helper must also preserve it. After a destination
  copy its ten words must remain intact until post. [IsolatedRow](Issued.lean)
  specifies each boundary. Geographical identity and the numerical source
  of floating seconds are outside the proof.
- The [publication contract](PUBLICATION.md) must hold. There is no newer
  post before the take. If another result replaces this one, the claim
  applies only with a corresponding history for the result actually taken.
  Other writes between acquisition and UI entry must miss the held slot.
  The [general UI theorem](Ingress.lean) also supports independently supplied
  held results. That interface requires the count bound and calculation
  evidence for a judged update.

## Two counterexamples to stronger claims

**A malformed count can bypass the list bound before admission.** The
[synthetic result](Lookup.lean) has count 13, twelve zero IDs and the
word 42 at byte 896. The [full-register execution](ListedRun.lean)
starts with selected ID 42. It reaches 0x401040ea with x20 pointing at
byte 896. That is the first byte beyond the twelve 40-byte rows. It is
inside the result object. A zero display word there at relative offset
12 passes the modeled comparison. The later integer packet
builder treats count 13 as empty. The earlier search has already consumed
an extra word. [Later.retain](Append.lean) excludes count 13 for the
proved copy sequence starting with a valid count. No claim is made that
normal operation produces this malformed input. A defensive change would
validate the count before the first search. It would require a new link
and new evidence.

**The screen can suppress an admissible score.** The instruction at
0x401040f6 compares the display value with the binary32 constant
0xc7afc800 at 0x401e0d0c. The [linked threshold proof](Display.lean)
and [rounding model](Screen.lean) cover the first ten ticks above
1,820,000,000. With the stated nearest-even conversions, ticks one
through eight round to −90,000 ft. The strict display test fails even
though the integer gates accept them. Tick nine passes. This is a
conditional arithmetic example. It does not show that a flight supplies
such a score.

## Entry conditions and exclusions

- The result is coherent, still held and belongs to the intended update.
  The fully sampled proof establishes the count bound. Field identity,
  prior history, clock validity and freshness are host obligations.
- [screen_update](ScreenUpdate.lean) starts before the presence load at 0x40104064.
  It requires the [ROM and memory conditions](COORDINATES.md). It covers
  both coordinate fallthroughs. The earlier [sampled_update](FullUpdate.lean)
  remains available for clients that already supply one of the three branch
  states and evidence that any selected destination was sampled.
- Register x18 points to the result, x24 to its count, x27 to the panel
  and x9 holds the clock. The [linked display execution](SCREEN.md)
  supplies the actual CPU state to the alternate chooser. That chooser
  feeds this watch window. The primary reload remains a projection.
- Instructions and data must be installed at the specified addresses.
  The memory is normal, aligned, accessible and disjoint as required by
  the individual contracts. The clock and shadow calls must return,
  preserve their saved registers and respect [Environment](Barrier.lean).
  Private storage must miss the protected bytes. The shadow may also
  change panel bytes 392–426 and stack bytes 296–307. Direct writes may
  touch panel bytes 392–426 and 1252–1295, stack bytes 16–19 and the 44
  statistics bytes starting at 0x4ff26ae8. The callee interiors and other
  tasks' writes are outside this proof.
- The source of floating seconds, unmodeled status flags, exceptional execution,
  real-time behavior, audio, rendering and service authorization are
  outside the claim. [Worker](WORKER.md) and [publication](PUBLICATION.md)
  state the separate upstream obligations.

## Reproduction

Run `make -C verified core-p4-glide-check` against the matching build.
The [sweep replay](SweepReplay.lean) uses two synthetic sets of flight
and terrain inputs. It computes both listed scores and a destination
score, runs the copies, posts and takes the result, then continues on the
same memory to dispatch. The 32 cases vary the coordinate outcome, producer
and number of later posts. They compare all 960 bytes at acquisition or
after three more posts. They also check prefix preservation during the
next calculation. Changing each byte of a two-row prefix in turn checks
the sensitivity of the test comparator. The replay supplies synthetic
floating values and host inputs. It does not execute a complete firmware loop.

The [full-register cases](SCREEN.md#reproduction) cover search, display,
reload and both writebacks. [Seconds](SECONDS.md) adds 40 setup and return
cases and 80 denied loads. The separate [UI replay](PanelReplay.lean) checks 50 record cases, every one of
the 44 branch schedules over 1,020 protected bytes, 16 quantizer cases,
91 searches on legal counts, three malformed or absent cases and six
display comparisons. The 64 connected executions cover all three entries
with 32 dispatches and 32 rejections. Two negative cases check that
fallthrough to the ROM sequences is outside the older entry contract.
The [coordinate tests](GeoReplay.lean) exercise both sequences separately.
[Paired mutations](continuity_faults.py) change both file views at 85 sites, re-read
them and require the named proof to reject the change. Each proof group
also runs on an unchanged image. These tests cover selected defects.
The [dependency audit](Audit.lean) covers 398 theorems and
[one definition](Interpret.lean) that constructs a frame and its
interpretation. [External replay](README.md#external-proof-replay)
checks their exported dependencies separately.
