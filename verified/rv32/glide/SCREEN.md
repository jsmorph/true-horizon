# From the held result to the chooser record

**Verification statement.** For the [recorded P4 images](evidence.json),
[screen_update](ScreenUpdate.lean) proves how one published result is
used by the panel under the conditions below. The linked UI instructions
start at 0x40104064. The selected field, the decision to show it, all
ten words loaded for display and the previous chooser record are
conclusions. On rejection the machine clears the flag and goes to
0x401039be. On acceptance the state reached at 0x40104148 supplies
the alternate chooser. Its linked return writes the exact eight bytes
used by the retained-state proof.

The theorem covers both publishers, a take of that version and any finite
number of modeled later posts. It preserves the identity of the held
960-byte slot. [Actual](Actual.lean) carries the result on to the
[conditional dispatch claim](CONTINUITY.md). The theorem distinguishes
a display rejection, a watched-score rejection and a judged outcome.
A judged outcome can suppress notification. [Watch time](SECONDS.md)
uses the binary32 seconds at byte 28 of this same field.

## What each proof checks

| Requirement | Executable evidence | Review boundary |
| --- | --- | --- |
| G32 · Direct destination | [Coordinates](COORDINATES.md) checks the presence byte and both binary64 pairs. The actual exit supplies the next input. | Two ROM arithmetic and return contracts. |
| G23 · First listed match | [Find](ListedFind.lean) executes the [19 linked instructions](ListedMachine.lean) at 0x4010432e with full pointers. Count zero or ID 65535 yields no row. Otherwise the first matching index i gives x20 = x18 + 416 + 40i. | Count at most 12, derived from the sampled worker history. |
| G33 · Display decision | [Test](GuardTest.lean) compares field offset 12 with the linked binary32 −90,000 ft. Only strictly greater values pass. Both zero signs and positive infinity pass. Negative infinity and all NaNs fail. The model sets the sticky invalid bit on NaN. [Clear](GuardImage.lean) writes zero to panel byte 898 on either failure path. | FLW and FLT.S use the [explicit floating-register model](GuardMachine.lean). Normal completion, with no traps. |
| G34 · Field and timer handoff | [Delivery](GuardBind.lean) proves each of the ten registers loaded after setting byte 898 equals its original row word. [Resume](Resume.lean) executes the seven instructions at 0x4010412c and proves full state equality with the alternate reload contract. The three stores precede the corresponding overwrites of x14, x13 and x12. | Flag and copy stores must miss the acquired slot. The selection inputs, objects, stack and constant must satisfy the [address conditions](Actual.lean). |
| G25 · Retain the election | [Refinement](CommitResult.lean) proves both linked writebacks from the actual winner, command, challenger and clock. [Handoff](CommitLink.lean) supplies the exact returned memory to the alternate comparison stage and tracks all eight record bytes to the watch entry. | [Comparison](COMPARISON.md) executes the intervening branches and stores with explicit external call contracts. |

The direct destination skips the list. It uses offset 920 even if another
row has the same identifier. Failure of the height comparison ends that
decision. No second search occurs.

| Command in packet word at byte 132 | Steps | Winner and challenger | Start time |
| --- | ---: | --- | --- |
| 0 | 6 | Low 16 bits of the winner, then 65535 | Retained |
| 2 | 10 | Low 16 bits of the winner and challenger | Replaced with x9 |
| Any other word | 8 | Low 16 bits of the winner and challenger | Retained |

The primary record begins at panel byte 340 and the alternate record at
1244. The primary return uses JAL and the alternate return uses C.J
on the ten-step path. The composed watch claim uses the alternate route.

## Negative case

[Listed.overrun](ListedRun.lean) executes 76 instructions with a result
at 0x1000 and panel at 0x3000. Count 13, twelve zero IDs, selected ID 42
and word 42 at result byte 896 lead to 0x401040ea with index 12 and
x20 = 0x1380. This reads the presence word as an ID. It is an extra row
inside the object. It demonstrates the missing defensive bound before
the search, outside the proved history. No normal worker trace producing
that malformed result is asserted.

## Preconditions and exclusions

- [ScreenInputs](Actual.lean) states code installation, mapped and
  aligned storage, pointer identity, separation, clock, result retention
  and the reached-state memory obligations. The worker must have sampled
  a destination when byte 896 is nonzero. There must be no superseding
  post between the chosen post and its take.
- The result includes the [published flight and terrain calculations](CONTINUITY.md)
  under their stated assumptions. Correct device inputs, the production
  of binary32 field values and geographical identity remain external.
- The P4 model, instruction decoders, floating semantics, ROM contracts,
  program loader and extraction from the two files remain trust boundaries.
  The [comparison proof](COMPARISON.md) executes the branches and stores.
  Only the external calls have supplied effects.
  The combined theorem makes no continuous whole-firmware execution claim.
  Real-time deadlines, physical testing and operational approval are outside scope.

## Reproduction

Run `make -C verified core-p4-glide-check` with the matching build.
[Search](ListedReplay.lean) tests all 91 positions and misses for legal
counts, makes the first unexamined row a device, checks three early exits
and reproduces the malformed case. [Display](GuardReplay.lean) checks
13 encodings at three offsets with both prior invalid states, all ten
loads on acceptance and the no-field exit. [Writeback](CommitReplay.lean)
checks 50 combinations against the memory specification across all 1,536
panel bytes. [Sweep](SweepReplay.lean) carries the actual machine outputs
through 32 connected cases. [Paired mutations](continuity_faults.py)
include 27 changes to these windows, covering branches, offsets, data,
registers and stores. The [recheck procedure](README.md#external-proof-replay)
states the independent checker's exact coverage.
