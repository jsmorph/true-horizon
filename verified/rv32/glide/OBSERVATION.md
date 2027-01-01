# One judged update, from flight inputs to dispatch

**Claim.** For a watched field and a bounded list of admitted alternatives,
[observation_image](Observation.lean) proves the result of the linked P4
computations under the input and transport conditions below. All machine
entries use the same code, platform and external read function. The proof
constructs the flight solutions, scanned profiles, rank calls, election,
watch state and dispatch decision from executions. These are conclusions.

For every candidate ID other than 65,535 at the dispatch boundary, the ID
belongs to the settled row, that row has a nonnegative sampled margin,
its margin exceeds or equals the filtered watched margin plus 500 ft, and
none of its planned samples is missing. If any admitted row is reachable,
a reachable alternate is available to the watch. The latch and dwell rules
can still suppress a notification. The watched level is nonnegative exactly
when its route score reaches 2,000,000,000.

| Boundary | Machine result | Host condition |
| --- | --- | --- |
| [Flight to route](Trip.lean) | The observed start, loss rate and reserve are used in the arrival and minimum calculations. A positive transferred rate implies an accepted flight solution. Score and limiting location are read from the returned packet. | Flight words 11, 12 and 14 reach field words 0, 1 and 2 unchanged. The route array matches the planned grid. |
| [Route to rank](Batch.lean) | Every present slot has a derived route, a returned raw level and its priority key. Skipped slots contribute zero. | Copy field word 7 to rank word 0 and preserve runway attributes, incumbent flag, original order and returned words 4 and 5. |
| [Rank to selection](Ballot.lean) | The chooser reads the corresponding scores and IDs. If a reachable option exists, it cannot settle on a short option. | Supply the ordered keys, table, incumbent and timer state for the same update. |
| [Selection to watch](Observation.lean) | The compiled chooser writes the clock and either the settled ID and original score or 65,535 and zero. The next entry reads those same twelve bytes. | The watch pointer addresses byte 196 within the chooser object. Preserve those bytes between entries. Supply the watched score and the table of original field codes. |
| [Watch to dispatch](Through.lean) | The actual call, state writes, notice history, timer, candidate and continuation are reached in one machine execution. | Supply the previous state, valid storage and seconds to go. The result ends before device actions. |

**Scope.** Use the precise [flight](PERFORMANCE.md), [field](TERRAIN.md),
[selection](SELECTION.md) and [watch](CONTROLLER.md) domains. All present
fields in this claim are terrain-scanned. A missing-worker, early-rejection,
no-store or purely displayed estimate does not establish that premise.
`output` in [Trip](Trip.lean) reads a specific returned memory word. A
failed run produces no value. The transport hypotheses relate these words
to the following entry. The scheduler, packet assembly between entries,
field admission and freshness remain outside the machine proofs. In
particular, this is a composition of linked executions with explicit
conditions on the host. There is no boot-to-display theorem.

**Rounding.** [The route bound](RouteError.lean) applies to the score
in field word 7. It needs a gap-free profile and the specified rational
input relations. The proof derives a uniform error bound for every row,
including the capped terrain reserve, before taking the minimum. The
[unit conventions and budget](CHAIN.md) use the same discrete air model
and the same sampled positions. In the joined test the integer calculation
ties arrival and the second sample. Exact rational arithmetic makes that
sample limiting instead. The returned value remains within the bound.

**Independent checks.** [Joined cases](TripCases.h) emit 16 synthetic
updates, each containing eight controller packets. [Replay](Replay.lean)
runs the linked bytes on those packets. [Transport checks](transport.py)
cross-check memory values across the eight packets and across updates.
Two short options give way to a reachable one. A later reachable
challenger waits for the rival timer. The scenario includes a skipped
middle row, unsigned clock wrap and airport ID zero. Thirteen one-word
corruptions must fail at the expected boundaries. These observations
are included in the packet counts, never added a second time.

Run `make core-p4-glide-check` in `verified` for the existing application
or `make core-p4-glide` to rebuild. [Audit](Audit.lean) checks the theorem
dependencies. [Evidence](evidence.json) identifies the application, ELF,
model, staged headers, call corpus and replay counts for this build.
