# From a sampled score to a worker result

**Verification statement.** In the [recorded P4 application](evidence.json),
the two compiled copies after `Sweep::judge` transfer every word of the
returned field into the worker's result. The listed copy appends at the
old count and increments it once. The destination copy leaves the count
alone. Neither changes any other byte.

For terrain-scanned fields there is an additional, conditional score
claim. Under the [caller conditions](ThroughCopy.lean), the score
in the retained field at post entry equals the integer returned by the
[flight and terrain calculation](Trip.lean). This claim includes a
projection of the score store and both return paths. The caller must
supply a valid saved stack frame. For a [fully sampled sweep](CONTINUITY.md), the proof derives retention
through later sampled calculations and copies. External writes must
respect the stated limits.

## Requirements and evidence

| ID | Required result | Evidence and conditions |
| --- | --- | --- |
| G17 | Carry word 7 of the field packet to the integer member of `Spare`, including zero. | [trip_store](Score.lean) starts at the return to 0x40104dc2. The packet must have started at sp + 76. Its word at sp + 104 determines the branch. Both paths store at x9 + 12 and finish at 0x40104bce. The contract for the ROM call is below. |
| G18 | Append a listed field from sp + 168 at result byte 416 + 40 times the old count. Store the new count at byte 412. | [Listed.copy_image](scatter.py) checks the 80 bytes starting at 0x4010567c. The old count must be below 12. This is an entry condition. Consumer rejection of a bad count cannot protect a worker store. |
| G19 | Copy the destination from sp + 112 to result byte 920. | [Destination.copy_image](scatter.py) checks the 60 bytes starting at 0x40105b10. Both copies require x8 to point to the intended live result, a readable, separate stack record and mapped destination addresses. |
| G20 | Keep all ten words in order, including the score at byte 24. Limit stores to the specified record and count. | [Stored.result](Copy.lean) proves the word and byte conditions for arbitrary contents. [listed_member and destination](Capture.lean) recover the fields at post entry if this record remains intact. Membership additionally requires the final count to include this row and be at most 12. |
| G21 | Preserve the integer score through the post and take. | [listed_score and destination_score](Score.lean) use the same physical word at the end of G17 and start of G18 or G19. [at_post](Capture.lean) starts with the worker's actual memory and derives the held bytes for an uninterrupted take. [relay_image](Relay.lean) handles replacement, in which case the latest result wins. |
| G22a | Execute the time calculation, including the low-speed branch, saved-link load and exact time-word store. | [Worker time](WORKER_TIME.md) proves the linked instructions after the path call under its explicit input and rounding-mode conditions. Its result is not yet composed with G22. |
| G22b–e | Connect the native flight result, actual time calculation, return and copy. | [Native flight to worker copy](WORKER_RETURN.md) establishes the time-word provenance and actual return path from the native flight-controller entry. The earlier construction of that entry state and the complete integration into G22 remain open. |
| G22 | Recover the copy entry, result pointer and integer score through the two returns. | [through_copy](ThroughCopy.lean) composes the field call, both projected returns and the two linked copies. It derives score retention from the saved frame and call footprint. |

### What happens before the copies

[The decoder](Flow.lean) checks both byte views of six instruction
ranges. [The return model](Epilogue.lean) follows the saved return
address to 0x40105084, checks the jump to the time calculation and
accounts for both arms of its floating-point comparison. The first
return pops 160 bytes. The second pops 208. The caller recovers its
result pointer from the saved x8 and returns to the listed or destination
copy. [The stack proof](Stack.lean) shows that the time store at field
offset 28 and the three other stores leave the word at offset 24 intact.

The projection permits arbitrary floating-point store values. A separate
[linked worker time theorem](WORKER_TIME.md) now proves the time word
from its raw distance and ground speed inputs. It does not discharge
this projection yet. It covers
ordinary completion of both branches without asserting which one executes.
The call to `Ask::path` must return normally with its saved registers
restored. Within the 416 live bytes above the call stack pointer it may
overwrite its 84-byte return object at offset 28. Other memory outside
that interval is unconstrained. This call footprint is a condition on
the callee. Its interior is outside the projection.

### Two different kinds of instruction evidence

G18 and G19 use [mixed-width execution](Mixed.lean). The generated proof
checks the application and ELF bytes, decodes each instruction and proves
a path through the loads, address arithmetic and stores. The specification
of the final memory is in [Copy.lean](Copy.lean), separate from the generator.
These paths start *after* the call to `judge`.

G17 uses a smaller [instruction model](Score.lean). It tracks the program
counter, stack pointer, x8, x9 and the score store. The image theorem
checks both file views. The control theorem checks the branch, jumps,
stack offset, ROM target and destination. Instructions that cannot
modify the tracked state advance the projected program counter. An
unrecognized encoding stops this interpreter. All instructions must
complete normally, loads must be from ordinary memory and the store must
be permitted. The model makes no assertion about floating-point results,
exceptions or timing.

A nonzero score calls 0x4fc007c0. The ROM must return to the link address
with sp, x8 and x9 unchanged. The proof permits arbitrary memory contents
on return from ROM. It derives the first store of the integer score even
under that assumption. Zero takes the other branch and makes no ROM call.

### Remaining obligations

1. The worker must choose the correct field, supply its inputs and point
   x9 at that field's `Spare`. The proofs do not establish airport identity,
   geographical input accuracy, which calls are made or worker loop bounds.
2. At entry to the field computation, the saved return addresses and
   object pointers must match the [frame layout](Stack.lean). The
   [frame proof](Frame.lean) derives their preservation through the field
   and score store. On the nonzero path ROM must leave these sixteen
   stack bytes unchanged. The caller prologue and memory allocator remain
   external.
3. [Later.retain and posted](Append.lean) derive retention of earlier rows
   and their membership at post through any sequence of the two linked
   copies starting at a valid count. Between copies the count and already
   completed rows must survive. The back slot at publication must be the
   same one. For the separate destination, require its ten words to
   survive to post. [produced](Linkage.lean) identifies the score and
   stored binary32 seconds at the derived offset in the captured bytes.
   [at_post](Capture.lean) delivers that exact capture if no newer post
   intervenes. [Origin.watch](Linkage.lean) uses that payload and a matching
   alternate trace. [The fully sampled proof](CONTINUITY.md) derives
   every admitted score from its calculation under G29–G31.
   An arbitrary unsampled, unavailable or early-return field has the
   copy guarantee only. No origin theorem is inferred from a plausible score.

### Tests

[Replay](RelayReplay.lean) checks seven projected scores, including zero,
the admission boundary and the largest unsigned word. It also performs
12 consecutive appends and a destination copy for each producer, then
runs publication and take on that memory. It checks the count after each
copy and all 960 received bytes. [Instruction changes](faults.py) exercise
eight worker sites. [Four additional tests](score_faults.py) change both
images at the score load, branch, ROM call or store. Each must fail the
control theorem at the expected line. These synthetic tests provide no
evidence about the physical ROM or processor.

[Return replay](ReturnReplay.lean) tests 182 combinations of the 13
field positions, seven scores and two time values through the projected
returns and actual copies. It also checks rejection of a corrupted first
return link for every combination.
