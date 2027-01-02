# Linked worker time calculation

**Verification statement (G22a).** For the exact application and ELF in
[evidence.json](evidence.json), starting at 0x40104fe0 after the return from
`Ask::path`, [WorkerTime.complete](WorkerTimeEnd.lean) proves normal
completion through the actual binary32 arithmetic, comparison, branch,
saved-link load and time-word store, in the stated RV32 model. The
execution ends at 0x40105014 after 15 instructions if the unsigned ground
speed word exceeds 10 and 14 otherwise. The only potentially changed memory is the
four-byte time word at the input field pointer plus 28. The stack
pointer and field pointer are unchanged. Register x1 is restored from
the input stack pointer plus 204. Register f15 contains exactly the
stored word. The theorem quantifies over the raw binary32 distance,
the unsigned speed word and the other entry-state values, subject to
the entry conditions below.

## Requirement and mathematical specification

The distance input is the binary32 value in f8, in nautical miles.
The speed input is the unsigned word at sp + 72, in tenths of a knot.
Let R be binary32 rounding to nearest, ties to even, with the IEEE
infinity and NaN results for the modeled operations. Then the required
result is

```
v = R(R(unsigned_speed) / 10)
seconds = R(R(distance / v) * 3600)  if v > 1
seconds = +infinity                 otherwise
```

The first line denotes an unsigned-to-binary32 conversion and a separate
binary32 division by ten. It does not denote a single rounding of the
exact rational speed. The [formal expression](WorkerTimeProof.lean)
uses precisely those two operations. [speed_gate](WorkerTimeResult.lean)
proves the comparison is equivalent to the integer test
`unsigned_speed > 10` for **every** unsigned 32-bit speed, including
values that are not exactly representable in binary32.

[FP32Grid](FP32Grid.lean) expresses binary32 magnitudes as integers in
units of the least positive subnormal, 2^-149. [FP32Round](FP32Round.lean)
proves that rounding minimizes the exact rational error across the
representable grid and resolves ties to an even encoding. The virtual
next magnitude above the largest finite value gives the overflow
threshold and round-to-infinity decision. [FP32Ops](FP32Ops.lean) proves
signed and unsigned conversions, multiplication and division for finite
operands (nonzero divisor for the rational division theorem), with
explicit special-value branches for signed zero, infinity and canonical
NaN. [FP32Bounds](FP32Bounds.lean) proves the speed-gate bound.
These are mathematical rounding proofs, not just examples of host
floating-point arithmetic.

## Executable correspondence

[WorkerTimeMachine.linked](WorkerTimeMachine.lean) checks the 52-byte
main region, the 10-byte low-speed branch and four literal words in
both file views. It checks the decoded instructions and their exact
addresses. The execution proof reads the installed code at each PC,
checks all bytes of every ordinary-memory access, and executes the
instruction effects rather than accepting the stored seconds as input.
The memory and register results in G22a follow from this execution.
The proof uses a custom instruction semantics extending the existing
mixed-width model; it is not a proof of the processor implementation.

The entry conditions are installation of that exact code, the stated
entry PC, the four separately checked literal values in ordinary
memory, and normal mapped access to the speed, saved link and result
word. The actual processor must execute dynamic rounding-mode
instructions with FRM = round-to-nearest-even. The model tracks sticky
invalid, not the other FCSR flags. The result theorem does not assert
a postcondition on the flags. Exceptional completion, instruction
fetch faults, asynchronous interference and timing are outside G22a.

## Reproduction and independent comparison

The existing `core-p4-glide-check` also builds [FP32Compare.cpp](FP32Compare.cpp)
as an independent host IEC 60559 binary32 reference, with fast math
and fusion disabled and FE_TONEAREST set. [WorkerTimeReplay](WorkerTimeReplay.lean)
compares 5,777 conversion, product and quotient rows (edge encodings
and fixed-seed cases), 11,554 linked time traces with both initial
invalid-flag values, and 492 deliberately denied data mappings. NaN
output payloads alone are canonicalized by the host test. The 13
[paired mutations](continuity_faults.py) change individual instruction or
literal bits in both file views and must fail the specified linked-image
proof. These are additional tests of the model and binding. The existing
WAMR and connected replays remain separate evidence for the other glide
cores and their composition.

## Open obligations

G22a does not prove that the distance or ground-speed input represents
the actual aircraft and selected destination. In particular the entry
is **after** the unverified body of `Ask::path`. The saved stack frame,
actual rounding mode and actual data mapping still need to be justified.
[G22b–d](WORKER_RETURN.md) now compose G22a through the actual path
return, judge return and field copy from an admitted native-controller
entry. The complete worker publication and dispatch chain has not yet
been composed with G22a. The prior [projected return theorem](ThroughCopy.lean)
continues to admit arbitrary floating store values. The physical meaning,
uncertainty, provenance and freshness of the inputs, and the end-to-end
output requirement remain open. No operational approval is claimed.
