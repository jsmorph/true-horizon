# G27 · From the selected field to watch time

**Verification statement.** For the [recorded P4 application and ELF](evidence.json),
[Clamp.complete](ClampLink.lean) proves that execution at 0x401042ae
reads the binary32 word at x20 + 28, clamps it and returns the least
integer greater than or equal to that clamped value in x11. This holds
for every input bit pattern and either initial invalid flag. Execution
reaches the watch setup with x20, x27, the stack pointer and all memory
unchanged, and x21 = x27 + 1144.

| Raw input | Clamped value | Integer result |
| --- | --- | --- |
| Negative finite, either zero or negative infinity | Positive zero | 0 |
| Positive finite below 240 | Input | Ceiling, including 1 for the least positive subnormal |
| At least 240 or positive infinity | 240 | 240 |
| NaN of either sign | 240 | 240 |

A NaN selects the numeric operand at the minimum instruction. It can
therefore give the longest admitted time. Whether such data should
instead suppress the watch is a requirements decision.

## Evidence and assumptions

1. [The decoder and linked schedule](ClampMachine.lean) cover 40 bytes,
   ten setup instructions and the JAL. The four-byte literal at 0x401e1120
   is 0x43700000. Both file views must agree.
2. [Clamp.exact_clamp](ClampFloat.lean) proves the bit-level result of
   FMIN.S then FMAX.S, including the tie between signed zeros.
   [Clamp.setup](ClampArgs.lean) gives the entire integer state at the
   call, including x15 = 0x401e1000, and the floating registers. The
   modeled invalid flag at this point is its old value OR a signaling
   NaN input. The two moves transfer bits without conversion.
3. [Arrival](Arrival.lean) executes the call, linked quantizer and
   continuation. For the exact clamped fraction N/D, the returned
   integer y satisfies N ≤ yD < N + D and y ≤ 240. The
   [proof of the inequalities](Seconds.lean) uses integer arithmetic.
4. [Span.attached and Span.retained](COMPARISON.md) carry the literal
   from the chooser return through the executed writeback and comparison.
   The same full integer and floating-register state at the comparison
   exit supplies the clamp. [The combined claim](Actual.lean) uses the
   selected word in the acquired result. The initial floating registers
   at the comparison entry and the external call effects remain supplied.

The local theorem requires installed code and two aligned, readable
words, with the correct literal. The combined claim requires separation
from stores and private memory. Trust includes the model of floating
instructions, normal memory, image loading and the processor. The proof
does not establish the physical meaning or freshness of the seconds
word, the policy for bad inputs, exception handling or timing.

## Reproduction

Run `make -C verified core-p4-glide-check`. [Replay](ClampReplay.lean)
uses 20 input words and both prior invalid states. It checks registers,
the flag and the quantizer result, then denies each load independently.
[Paired changes](continuity_faults.py) cover nine setup instructions, the
call and the literal. The [connected replay](SweepReplay.lean) installs the
literal before publication and executes setup on the retained memory.
