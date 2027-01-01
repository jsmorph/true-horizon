# One native decision on the ESP32-P4

For the staged build that also computes wind, terrain margins and reach
upstream of this decision, see [the glide verification statements](glide/README.md).

In this experimental panel build, [dispatch](Decide.h) selects the actual
Quiet, Shrinking, OutOfReach or Better branch for a judged glide update.
It replaces the stock alternate-field timer and last-offered ID in a
[staged copy](stage.py). WAMR observes the decision with a separate clock,
timer and bitmap. A disagreement increments a counter. It has no authority
to change the chosen alert. The regular sketch is unchanged. Use simulated
inputs only.

## What the proof covers

[The file theorem](Image.lean) reads 264 bytes from the linked executable
and the ESP application image at the dispatch symbol. It proves byte equality,
unpacks the application bytes in little-endian order and proves
[Executes](Boundary.lean) for those words. The result quantifies over every
admissible call, initial memory, platform and sequence of device inputs.
The axiom check allows only `propext`, `Classical.choice` and `Quot.sound`.

| Part | Evidence and scope |
| --- | --- |
| Function entry | [Entry.lean](Entry.lean) decodes 13 compiler-generated instructions. The local RV32I model covers LUI, ADDI and SW with five-bit register fields. It handles the stack saves and stores of the three arguments. |
| Decision | [Steps.lean](Steps.lean) and [Paths.lean](Paths.lean) use the pinned LeanExe RV32 decoder and `run` for the next 53 instruction words. The proof follows every branch through the final jump. The assembly was written for this block and checked after linking. |
| State and behavior | [Correct.lean](Correct.lean) relates the result to [betterDwell and DwellRule](../Horizon/Better.lean). [Effects.lean](Effects.lean) proves the clock, timer, event, bitmap and memory outside the state object. The decision preserves all registers except ra, t1 and t2 and has no device effects. |
| Repeated calls | [History.lean](History.lean) connects every bitmap key to a duplicate-free list. An empty bitmap represents the empty list. A call preserves the representation of the list updated by `remember`. The next age is below 5000 ms. |
| Exit | The proved program counter is the linked address of the selected C++ continuation. The proof stops before its first instruction. |

The [source requirement](../SPEC.md#alternate-field-notices) counts consecutive
observations of the same qualifying field. The caller supplies the millisecond
tick in a1, an unsigned airport index in a2 (65535 means no candidate), and
the fallback event in a3 (0, 1 or 2). The block converts valid indices to
positive keys. It subtracts ticks modulo 2³². An overflowing addition of
elapsed time to the age always crosses the deadline. A new out-of-reach
event wins immediately and records a qualifying field. A mature Better
notice takes priority over Shrinking.

The 8216-byte object holds the three input words, previous tick, pending
key, age and 2048 bitmap words. At the start of a declaration the panel
clears it. The proof assumes an age below 5000 ms, writable aligned normal
memory, a disjoint stack frame, the specified register inputs and execution
from the function address. Interpreting the result as real elapsed time
requires uninterrupted valid observations with less than one full wrap
between them.

**The remaining trust boundary** includes selection and floating-point
qualification of the candidate, the fallback predicates, when the caller
invokes or resets the block, and what the C++ continuations display or
play. It also includes the ISA models, binding ELF symbols to those labels,
file input, loading the image, exclusive access to state and hardware
execution. There is no claim of a flashed board, flight suitability or a
whole-firmware proof. Other calculations in this build use the existing
shadow integration.

## Reproduce

Use the [panel build prerequisites](../runtime/README.md), Linux x86-64,
Lean 4.36.0 and the LeanExe checkout pinned in [lakefile.toml](../lakefile.toml).
The default path is `verified/.lake/packages/leanexe`. An absolute
`LEANEXE_DIR` can select an existing checkout. The checker compiles the
two required LeanExe modules and all proofs afresh. It checks their source
against the pin. The WAMR comparison uses the pinned distribution files.

```sh
make -C verified core-p4-dwell
make -C verified core-p4-dwell-check
```

The first command cross-builds and checks without uploading. With an installed
Arduino ESP32 3.3.4 core and the profile's libraries, set `P4_INSTALLED=1`.
The second repeats the proof and comparisons against the existing ELF and
application image under `verified/build/core/dwell/p4/`. Recheck every new
build. Changes in compiler output, ABI or branch layout can require proof
changes. [link.py](link.py) locates the executable segments and state symbol,
checks bounds and generates per-instruction goals. [reject.py](reject.py)
changes the deadline to 5001 ms in disposable copies of both files and
requires the Lean file theorem to fail.

[Replay.lean](Replay.lean) runs the extracted instructions in the model.
[Compare.cpp](Compare.cpp) checks the selected continuation, event, clock,
pending key, age and addressed bitmap word against WAMR on 103 synthetic
frames. These exercise all four exits, a missing candidate, bitmap boundaries,
clock wrap, sum overflow and the 4999/5000 ms threshold. On the stock Watch
traces, an A-to-B change at second 5 triggers an immediate stock offer.
The proved path and WAMR offer B at second 10. In the A, B, A trace the
stock code repeats A at second 21. The other two paths omit the repeat.
