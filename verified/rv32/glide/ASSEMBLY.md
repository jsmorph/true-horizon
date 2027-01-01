# From a published result to a glide alert

**Verification statement.** Given one retained result and the entry
conditions below, the [linked P4 application](evidence.json) builds the
chooser table from the fields in that result, runs ranking for exactly the
admitted rows and elects from their keys. The watch reads the integer score
of the designated field in the same result. A rejected watch input clears
the score and time and branches away from this notification call. For an
accepted input with the required route origins and state, the selected
alert branch satisfies the [judged update contract](OBSERVATION.md).

[The fully sampled case](CONTINUITY.md) derives the score evidence from
executed worker calculations. For independently supplied results the
principal theorems are [held_ballot and held_target](Held.lean) for
arbitrary result bytes and [update_image](Update.lean) for a judged update.
A result can contain a plausible score for the wrong field. The first two
theorems would still hold. The third requires matching route evidence for
the scores. None establishes the suitability of a landing site.

## Requirements and proof boundaries

| ID | Required result | Executable evidence |
| --- | --- | --- |
| G11 | Read the unsigned count at byte 412. Accept 0 through 12. Any other value, including a negative signed count interpreted as unsigned, produces an empty table without a field load. | [Payload](Payload.lean) derives the records from the 960 held bytes. [Count rule](Admission.lean) and [loop termination](Fill.lean) cover all input words. |
| G12 | For each 40-byte field starting at byte 416, read ID, integer score, surface and length at offsets 0, 24, 32 and 36. Admit exactly when ID is below 65,535, differs from the exclusion, score is in (1,820,000,000, 2,400,000,000], surface is 0–2 and length is 0–3. | [Row execution](Rows.lean) checks both branches. [Admission](Admission.lean) derives the predicate from unsigned arithmetic including subtraction wrap. |
| G13 | Keep one slot per field in original order. For a rejected row write level 0, ID 65,535, score 0 and key 0. For an admitted row use the score, attributes and the exact incumbent equality bit in the rank call. Store the returned level and key alongside the original ID and score. | [Rank call](RankCall.lean) checks the actual jump, nested execution, stack packet and return. [Origin](Origin.lean) reconstructs an offer for each successful call. [Table proof](Supply.lean) derives the chooser's arrays from memory. |
| G14 | Use one-based slots. Slot 0 has level and score 0 and absent ID. Use the last admitted matching slot for incumbent and rival, or 0 if absent. Pass through the timer and clock. Preserve all 13 watch words while building the table. | [Entry and return](Ends.lean), [induction and stores](Fill.lean) and [both compiled calls](BallotGate.lean) prove the result, including duplicate IDs. Inactive slots outside the count can contain stale data. |
| G15 | For a listed field or the separate destination at byte 920, accept exactly scores 1,800,000,125–2,400,000,000 and unsigned seconds 0–240. Store both on acceptance, zero both on rejection. Preserve the other 11 watch words. | [Target](Target.lean) proves the stores and return bit. [TargetGate](TargetGate.lean) checks the actual conditional branch, argument moves and call to the alert entry. The rejection claim ends at the branch destination. |
| G16 | Under the conditions below, supply the elected ID, original margin and clock to the watch. Preserve the existing filtered-margin, dwell and history rules. | [Joined](Joined.lean) derives the packet and byte transfers required by [Observation](Observation.lean). [Transit.judged](Connected.lean) connects the alternate chooser to this watch via the [compiled caller](CONTINUITY.md). [Update](Update.lean) is the separate conditional interface for independently supplied entries. |

The integer score is authoritative in the staged implementation. Zero
means unavailable. It cannot be replaced by a display float. ID zero is
valid. The lower alternate limit is strictly above −90,000 ft. The watch
limit keeps the biased sixteenth-foot value above the uninitialized
sentinel. The proof covers the policy as specified. Policy adequacy
requires a separate review.

## A disagreement at the screen boundary

The earlier screen code tests the display value against −90,000 ft
before calling the watch. For an input code of 1,820,000,001 the exact
margin is −89,999.9995 ft. The staged display conversion yields
−90,000 ft. The integer gate accepts this score if called, while the
screen predicate suppresses the call. The primary field display uses
the same strict comparison after selection.

[screen_edge](Screen.lean) proves the discrepancy for the first eight
integer ticks above the limit. It assumes nearest-even rounding on the
local binary32 grids for integer conversion and division. At tick nine
the display comparison passes. [The host regression](TransferTests.h)
checks ticks zero through ten. This example characterizes the arithmetic
on synthetic inputs. It does not establish that a particular flight
produces those inputs. [The linked guard](CONTINUITY.md)
uses the same threshold. [ui_image](Ingress.lean) follows its outcomes
under the stated floating semantics. The earlier count check and the
integer packet builder also disagree on the documented count-13 input.

## Where execution starts and stops

| Segment | Checked instructions | Entry obligations |
| --- | --- | --- |
| Publication | [Post, poll, ownership and payload](PUBLICATION.md) | One producer, one reader, a coherent pool and a completed worker slot. |
| Primary selection | From 22 bytes before the first fill call through chooser return. Compute the output address at x27 + 44 and input at x18 + 412. Exclude 65,535. | x18 identifies the held result. x27 points into the correct enclosing object. The [earlier loads](Reload.lean) supply x13–x15. x9 supplies the clock. |
| Alternate selection | From 38 bytes before the other fill call through chooser return. Compute the output at x27 + 948. The keys are always at output + 248. | x24 points at the held count. The [record reader](Reload.lean) supplies the exclusion at panel offset 896. Same identity, clock and timer requirements as above. |
| Watched field | From six bytes before the target call to rejection or, on the judged path, the selected dispatch continuation. | x20 points to the intended field, x21 to the watch and x11 holds integer seconds. The [alternate trace](Transit.lean) derives x21 and x11 from the previous return, selected field and held payload. |

[Prepare](Prepare.lean) checks the intervening stores against explicit
address separation. [Mixed](Mixed.lean) chains ordinary P4 runs with
decoded 16-bit move, add, load-immediate, AND-immediate, load-upper-immediate
and add-immediate steps in the same code map. [Generated file checks](windows.py)
bind both views of each caller instruction. A CPU implementation of
these semantics, the load map and valid memory layouts remain assumptions.

## What still requires evidence

1. The worker must finish the intended result. The [worker proofs](WORKER.md)
   cover the integer score store under a projected model, both compiled
   field copies, projected returns and the bytes presented to publication.
   The original frame, external call footprints, intervening writes, airport database lookup, coordinates and metadata
   remain obligations. The origin condition
   requires a matching computed score. It does not establish geographical
   identity or exclude two different routes having the same score.
2. Maintain the selected slot up to the start of the checked update.
   [Retention](Relay.lean) covers subsequent modeled posts. Other firmware
   accesses and the timing of the next take remain external.
   The [alternate trace](CONTINUITY.md) derives the shared words and timer
   update through the projection. The host is responsible for valid field
   designation, invocation and callee isolation. The primary chooser uses
   a separate object and does not feed this watch window.
3. Supply mapped, disjoint, aligned storage, the installed code and a valid
   previous watch and dwell state. The one-observation theorem requires
   the age bound and history preconditions. The [series theorem](Series.lean)
   states separate conditions across updates. No display, audio, processor
   timing, terrain between samples or flight authorization is claimed.

## Independent checks

[The fixture](TripCases.h) passes the field scores through the actual
desktop publication, packet builder and target function. [Transport](transport.py)
checks 16 successive updates and rejects 34 corrupted records. [Replay](PortReplay.lean)
executes the four new linked functions on the corresponding synthetic
inputs, including rank calls from the builder. It checks returns,
preserved registers, output words and read-only input bytes. Replays use
separate entry states. The formal caller proofs establish the connected
paths. [Instruction mutations](faults.py) change both file views together
at 45 sites and check that each decoded instruction differs from the
required one. This is a decoder sensitivity test. It does not measure
defect detection for arbitrary modifications.
