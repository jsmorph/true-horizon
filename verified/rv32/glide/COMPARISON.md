# G26 · Comparison, display and retained state

**Verification statement.** In the [recorded P4 images](evidence.json),
after the alternate chooser writes back, the caller reaches the first
time instruction at 0x401042ae in at most 153 caller steps. Every branch
uses the computed operands. At that point the selected field pointer,
result pointer, panel pointer, clock, stack pointer, held result, previous
watch state and updated chooser record have survived. The [combined
proof](Actual.lean) continues from that machine state through the
[seconds calculation](SECONDS.md) to the watch paths. The statement
requires normal data accesses and returning calls with the footprints
below. The bound counts each external call as one step.

## Review map

| Requirement | Proof and evidence |
| --- | --- |
| Execute the linked caller | [Span.linked](SpanCheck.lean) checks all 153 instruction starts from the two file views in the [17 blocks](Corridor.lean). The [decoder](SpanDecode.lean) includes the out-of-line reset, missing-field and mismatch blocks. The code map must supply the extracted words at their linked addresses. |
| Reach time setup | [Span.finish and Span.complete](SpanRun.lean) prove existence of a successful run. Every taken branch, fallthrough, jump and return moves forward in the checked block order, even when the numeric PC decreases. The only exit is 0x401042ae. |
| Execute the comparisons | [Span.tick](SpanCPU.lean) uses the integer and floating registers and little-endian memory. Signed branches use two’s complement. FLE.S compares the signed binary32 magnitudes with equal signed zeros. NaNs make it false and set the modeled invalid flag. No branch oracle or supplied store word is used. |
| Preserve registers | [Span.registers and Span.tracked](SpanRegs.lean) track x2, x9, x18, x20, x27 and the value in x15 needed for statistics stores. The proof follows the LUI and signed ADDI that form 0x4ff26ae8. |
| Contain writes | [Span.quiet](SpanSafe.lean) checks actual store addresses and widths. Direct stores can touch only panel offsets 392–426 and 1252–1295, stack offsets 16–19, and offsets 0–43 from 0x4ff26ae8. |
| Use the returned state | [Span.attached](SpanAttach.lean) starts from the linked chooser return, runs writeback, starts the comparison on its exit, and uses the complete comparison exit for the two FLWs and time setup. [Span.retained](SpanRetain.lean) establishes equality of all 960 result bytes, 52 watch bytes at panel offset 1144 and eight saved chooser bytes at offset 1244. The chooser bytes are compared with **post-writeback** memory. |

## What the caller still assumes

- [Mapping](SpanAttach.lean) requires the linked constant and aligned
  normal memory for each reached data access. [Mapped](SpanCPU.lean)
  only quantifies over prefixes reached by execution. It does not assume
  arrival at the exit, a particular branch or any register result.
- Two calls to the microsecond clock at 0x40123186 and one shadow
  comparison at 0x40102d7a are summarized at their JAL sites. They must
  return to the link and preserve saved registers. They may clobber
  integer caller registers and the floating state. Their internal device
  interactions, runtime and numerical correctness are outside the claim.
  Both may modify private storage. The shadow call may also write
  panel bytes 392–426 and stack bytes 296–307. Protected locations must
  avoid those writes and the direct store ranges.
- The floating state entering this region is arbitrary. Code is fixed,
  no concurrent writer changes protected data and the given processor
  semantics apply. The proof covers preservation through every branch.
  The diagnostic counters and other-field rendering policy have test
  coverage. Their functional correctness for all inputs remains open.

## A missing bound check

[Span.inconsistent](SpanCase.lean) proves a concrete 81-step execution.
The result has 12 listed rows and a return packet encoding winner 13
(index plus one). The caller increments the miss counter. It then
sets the other-field flag and copies 40 bytes starting at result offset
896. These are destination data. The first and last copied words are
1 and 42. The load stays inside the result allocation but outside the
list. A count check in the diagnostic expression does not protect the
subsequent display operation.

This example deliberately supplies an inconsistent winner at the
comparison entry. It shows the consequence of a bad packet. It does
not show that the verified chooser or the normal application generates
that packet.

## Reproduce

Run `make -C verified core-p4-glide-check`. [SpanReplay](SpanReplay.lean)
checks 44 distinct PC sequences across all 153 instruction starts.
It compares all eleven counters and status words, the complete copied or
unchanged field, the flag, the reset range on failure and every protected
byte. It covers elapsed-time wrap, invalid indices, both zero signs,
NaNs and infinities, and denies the winner load in each case.
[SweepReplay](SweepReplay.lean) runs 32 connected cases from the worker
through dispatch. [Paired mutations](continuity_faults.py) change both
file views at 12 sites and require the control and preservation check to
fail. These tests do not exhaust all instruction or data changes.
