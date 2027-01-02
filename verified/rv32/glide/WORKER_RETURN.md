# Native flight result through the worker field copy

**Verification statement (G22b–d).** For the exact P4 application and ELF
identified in [evidence.json](evidence.json), the theorem
[flight_to_copy](FlightTimeCopy.lean) connects the native flight controller,
the compiled `Ask::path` return, the binary32 worker time calculation, the
compiled `Sweep::judge` return, and the listed or destination copy. The same
intermediate CPU state and memory are passed between each modeled region.
Starting at the actual native flight-controller entry, under the explicit
packet, frame, access and rounding conditions in the theorem, the exact
ground-speed word produced by the native controller is used in the time
calculation. The distance is restored from the actual saved floating
register word. The resulting seconds word is stored at offset 28 in the
selected field, and the linked worker copy transfers that word to the
corresponding listed row or separate destination. No arbitrary time word
is assumed in this theorem.

## Requirements and evidence

| ID | Required result | Executable theorem |
| --- | --- | --- |
| G22b | Restore the caller frame after the time store and carry the resulting field into the correct copy. | [complete](WorkerReturnProof.lean) executes all 20 instructions at 0x40105014, restoring every saved integer and floating register, popping 208 bytes, returning via x1 with its low bit masked, and preserving memory. [through_time_copy](WorkerTimeCopy.lean) derives the correct return PC, owner pointer and source word from the frame and time execution, and composes both linked copies. |
| G22c | Transfer the native flight result to the worker time calculation without injecting ground speed or distance. | [flight_return](PathFlight.lean) starts at the actual `horizon_flight` entry, uses [the native performance theorem](Performance.lean), executes the two extra restores, jump and common 15-instruction path return, proves the saved frame survives the native controller, and derives the speed at sp + 72 from its output word 11. It derives distance f8 and field x8 from the saved frame. |
| G22d | Carry the calculated seconds into the selected field record. | [flight_to_copy](FlightTimeCopy.lean) derives the worker copy frame from the pre-controller frame and uses [through_time_copy](WorkerTimeCopy.lean). The stored seconds word is the expression in [G22a](WORKER_TIME.md), applied to the saved distance and the native controller's produced ground-speed word. |
| G22e | Set up the actual second `Ask::path` call in the worker. | [PathCall.complete](WorkerPathCall.lean) executes the four instructions at 0x40104fd4, establishes the path object pointer sp + 28, Ask pointer x9, raw bearing f18 in f10, return link 0x40104fe0 and call target 0x4001e34e. It preserves the stack, field pointer, distance register and memory at call entry. |

The three independently checked return regions are the 40 bytes after
the worker time store, the 30-byte common path epilogue and the 6-byte
post-controller tail. The 12-byte call setup is also checked against both
file views. Code installation, data mapping and the correct saved frame
are premises. The integer-native controller proof independently proves
the packet words and its memory footprint. [frame_apart](PathFlight.lean)
and [frame_word](PathFlight.lean) prove that the controller cannot change
the saved path or judge frame words used by the composition. The result
does not impose a value on the initial FP state of the integer routine's
return: the actual epilogue restores the distance that is used.

## Verification and comparison

[WorkerReturnReplay](WorkerReturnReplay.lean) checks 1,456 linked time,
return and copy traces spanning the 12 listed positions, the separate
destination, ground-speed and distance boundary cases and both initial
invalid-flag values. It checks all integer and floating registers at
the judge return, every copied field byte and the count. It separately
denies one byte of each restore word in 221 cases.

[FlightTimeReplay](FlightTimeReplay.lean) checks 125 flight-controller
input/output packets against the existing WAMR corpus and 750 linked
native-controller, path-return, time, judge-return and copy traces,
covering both copy forms and finite and nonfinite distance encodings.
It also exercises the four linked worker path-call instructions.
The cases begin at admitted native-controller inputs; they do not
simulate the earlier C++ construction of the packet. The time expression
is already independently compared to host binary32 in [G22a](WORKER_TIME.md).
The 21 additional paired image changes require rejection by the
associated linked-image proof.

## Open obligations

G22c–d do not yet connect the four worker call-setup instructions of
G22e through the entire `Ask::path` function to the native-controller
entry. [Packet construction](PACKET_HEAD.md) now covers the actual linked
packet producer and trigonometric call handoffs, but the libm bodies,
prologue, input filtering, atmosphere, turn and rejected-path memset remain
open. The common path return is proved independently even for a
rejection return, but no proof of the rejection output is inferred.
The original `Sweep::judge` distance and field identity, the actual
saved frames and the prior worker-loop admission also remain open.
[The native score-to-path theorem](SCORE_EXECUTABLE.md) now proves the
score read, ROM conversion argument, member stores and next path call.
It does not prove the nonzero branch's ROM body. The existing overarching
[through_copy](ThroughCopy.lean) and [screen update](ScreenUpdate.lean)
proofs still admit projected floating store values; G22d is a stronger,
separate executable segment, not a replacement of their premises.

The data layout, code installation, environmental and floating-mode
conditions in the component theorems must be discharged for the actual
system. The ledger and report are not evidence of boot-to-output
correctness or operational approval.
