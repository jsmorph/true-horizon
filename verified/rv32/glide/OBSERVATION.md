# Judged updates from flight inputs to dispatch

**Claim.** For a watched field and a bounded list of admitted alternatives,
[observation_image](Observation.lean) proves the result of the linked P4
computations under the input and transport conditions below. The [series proof](Series.lean) extends the claim to successive updates
in one declaration. All machine entries use the same code, platform and external read function. The proof
constructs the flight solutions, scanned profiles, rank calls, election,
watch state and dispatch decision from executions. These are conclusions.

[sampled_update](FullUpdate.lean) derives the sources of all listed
scores and the selected field on a [fully sampled sweep](CONTINUITY.md).
[Transit.judged](Connected.lean) discharges the downstream packet and admission
conditions for the [alternate trace](CONTINUITY.md). [update_image](Update.lean)
is the conditional interface for [separate entries](ASSEMBLY.md).
The table below states the combined contract. The standalone
`observation_image` interface also supports independently supplied packets.

For every candidate ID other than 65,535 at the dispatch boundary, the ID
belongs to the settled row, that row has a nonnegative sampled margin,
its margin is at least 500 ft above the filtered watched margin, and
none of its planned samples is missing. If any admitted row is reachable,
a reachable alternate is available to the watch. The latch and dwell rules
can still suppress a notification. The watched level is nonnegative exactly
when its route score reaches 2,000,000,000.

| Boundary | Machine result | Host condition |
| --- | --- | --- |
| [Flight to route](Trip.lean) | The observed start, loss rate and reserve are used in the arrival and minimum calculations. A positive transferred rate implies an accepted flight solution. Score and limiting location are read from the returned packet. | The scan pointer addresses byte 48 of the flight packet. Preserve those twelve bytes during acquisition and supply the planned samples. |
| [Route to rank](Batch.lean) | Every present slot has a derived route, a returned raw level and its priority key. Skipped slots contribute zero. | Establish the origin of the score in each admitted field and supply correct metadata. [The row proof](Rows.lean) checks the score load and the nested call. |
| [Rank to selection](Ballot.lean) | The chooser reads the corresponding scores and IDs. If a reachable option exists, it cannot settle on a short option. | Supply prior IDs, the intended exclusion and timer state. [The caller proof](BallotGate.lean) derives the table, key pointer and contents. |
| [Selection to watch](Observation.lean) | The compiled chooser writes the clock and either the settled ID and original score or 65,535 and zero. The next entry reads those same twelve bytes. | Select the intended held field. [Transit.interval](Connected.lean) derives the watch address and twelve retained bytes on the alternate trace under the stated memory conditions. [TargetGate](TargetGate.lean) proves preservation through the target stores and the branch. |
| [Watch to dispatch](Through.lean) | The actual call, state writes, notice history, timer, candidate and continuation are reached in one machine execution. | Supply the previous state, valid storage and seconds to go. The result ends before device actions. |

**Scope.** Use the precise [flight](PERFORMANCE.md), [field](TERRAIN.md),
[selection](SELECTION.md) and [watch](CONTROLLER.md) domains. All present
fields in this claim are terrain-scanned. A missing-worker, early-rejection,
no-store or purely displayed estimate does not establish that premise.
`output` in [Trip](Trip.lean) reads a specific returned memory word. A
failed run produces no value. A host copy condition only constrains a
word **if** the producer returns it. The execution proofs must establish
that each producer actually returns and writes the word. The [publication proof](PUBLICATION.md)
and [assembly proof](ASSEMBLY.md) cover particular linked regions. The
scheduler, writes outside the [worker windows](WORKER.md), supplied data,
selection of the watched field and freshness remain external. There is no
boot-to-display theorem.

**Radial branch.** [path_reach](Trip.lean) uses the same flight entry and
storage requirements. It derives the accepted flight solution, the exact
count of interior samples and the distance in word 5 of the radial packet.
The link to the reference fold is given by [reach_image](Survey.lean).
This alternative computation is independent of the field election.

**Terrain provenance.** The candidate's one-based slot indexes the flight
and scan entries recorded by [the batch](Batch.lean). A skipped slot
retains its place. Equal identifiers or margin values do not allow a
different slot's route to serve as evidence. Supply a grid entry and
a cache read contract for each sample **position**, including repeated
heights. [reachable_tiles](TileChain.lean) then proves acceptance of each
cell and presence of all four raw samples for this candidate. The claim
does not establish the geographic placement or accuracy of the tiles.

**Rounding.** [The route bound](RouteError.lean) applies to the score
in field word 7. It needs a gap-free profile and the specified rational
input relations. The proof derives a uniform error bound for every row,
including the capped terrain reserve, before taking the minimum. The
[unit conventions and budget](CHAIN.md) use the same discrete air model
and the same sampled positions. In the joined test the integer calculation
ties arrival and the second sample. Exact rational arithmetic makes that
sample limiting instead. The returned value remains within the bound.
For a dispatched candidate the [report](Observation.lean) also proves that
every compared rational margin is nonnegative and at least 500 ft above
the *computed filtered* watched margin. The comparison does not replace
that filtered value with an ideal aircraft state.

## Repeated decisions

**Claim.** [series_image and cold_series](Series.lean) cover any nonempty
finite sequence of judged updates within one declaration. Each step
has an execution satisfying the single-update claim. It carries the
filter and timer state forward, keeps the dwell age below 5,000 ms and
preserves all recorded keys. A Better branch requires a previously
unrecorded, nonzero key and adds it to the history. The key is the
airport identifier plus one. Airport zero is valid. OutOfReach can also
record a key. The history contains no duplicates.

| Boundary | What the proof requires or derives |
| --- | --- |
| First entry | Supply a valid initial watch, dwell age below 5,000 ms and a bitmap representing the declared history. The cold case derives these from the specified reset values and cleared bitmap. The reset routine is outside the proof. |
| Between entries | Keep the same watch address. Preserve its words 5–12, the dwell clock, pending key, age and bitmap from dispatch to the next chooser entry and from chooser return to notification entry. |
| During the chooser | [interval_image](Series.lean) proves preservation from the linked execution. The protected bytes must be disjoint from its packet accesses and stack frame. |
| Next entry | The proof derives watch validity, the age bound and the next bitmap contents. Each new observation still requires its own field, packet and clock assumptions. Host updates to incumbent and rival state are tested separately. |

These results end at the decision branches. A branch does not establish
that any alert was delivered or acknowledged.

## Regression evidence

**Sign regression.** With the loss rate fixed at 600 ft/NM, the
[host case](Compare.cpp) computes 4,256 − 5 × 600 − (256 + 2⁻¹⁵) − 1,000.
The exact result is −2⁻¹⁵ ft. The stock calculation rounds the penultimate
value to 1,000 and returns zero. [elevation_boundary](RouteError.lean)
checks the binary32 elevation ceiling and proves the negative score in
word 7 for that field execution and four flat samples. It does not
verify the stock compiler or predict a physical measurement discrepancy.

**Independent checks.** [Joined cases](TripCases.h) emit 16 synthetic
updates, each containing ten controller packets and one peak call. [Replay](Replay.lean)
runs the linked bytes on those packets. [Transport checks](transport.py)
cross-check memory values across the packets and across updates.
Two short options give way to a reachable one. A later reachable
challenger waits for the rival timer. The scenario includes a skipped
middle row, unsigned clock wrap and airport ID zero. The last challenger
waits at 4,999 ms, reaches Better at 5,000 ms and stays quiet at 6,000 ms.
The checks reject 34 single-word changes, including publication, take, field inputs,
the table, keys, watched score, each of the eight watch state words, the three dwell words, a history read and the branch
and bitmap outputs. These observations
are included in the packet counts, never added a second time.

Run `make core-p4-glide-check` in `verified` for the existing application
or `make core-p4-glide` to rebuild. [Audit](Audit.lean) checks the theorem
dependencies. [Evidence](evidence.json) identifies the application, ELF,
model, staged headers, call corpus and replay counts for this build.
