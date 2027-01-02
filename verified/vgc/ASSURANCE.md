# VGC 0.1.0 — executable verification statement

**Claim.** For each of the 29 function symbols in the standalone
[verification manifest](evidence.json), the exact linked little-endian
RV32 instructions, including the return, implement the corresponding
[public discrete contract](CONTRACTS.md) for every admissible entry in
the pinned, specialized LeanExe instruction model. The proof is not
limited to the tested input rows.

**Machine postcondition.** For any modeled platform, device-input stream,
register file, code outside the function, and initial memory satisfying
the entry contract, execution terminates at the incoming aligned return
address. Scalar functions use the fixed instruction count, including
return; array functions use the exact count in the loop theorem for the
number of supplied elements. The returned low/high words satisfy the
specified rule, all memory and device effects are preserved, and
all registers outside the declared scratch set (x5–x7, x10–x17,
x28–x31) are preserved. For the
three array functions the count register and mapped aligned readable
array must agree. Execution uses ordinary immutable code and no
interruption or concurrent memory modification. A valid output means
only the stated discrete result; the sensor, aircraft, terrain and
caller assumptions are external.

The statement is formalized by
[`GlideRV.Verified`](../rv32/glide/FileCore.lean) for the 26 straight-line
procedures and [`GlideRV.Stream.Checked`](../rv32/glide/LoopFile.lean) for
the three loops. Each generated `VGC.<name>_file` theorem applies one of
those predicates to the actual ELF bytes. Every theorem is checked with
Lean's kernel (including kernel-decided instruction encodings) and only
`propext`, `Classical.choice` and `Quot.sound` are permitted. No
`sorry`, native-decision axiom, unproved internal call, C compiler result
or opaque library routine is assumed in these executable theorems.

## Evidence and interpretation

- The artifact is assembled from the existing Lean emitter, then linked
  from the archive with all 29 functions. All 3,380 code bytes match
  the previous Horizon-linked file proof record at commit
  `f4131e09a7acc86745c789be38f52e1ddff7e03e`. Addresses in the standalone
  fixture differ; proofs are instantiated at the actual addresses.
- The Python symbol-table reader proposes each address and size. Lean
  independently reads the executable segment at the proposed location and
  checks the exact instruction list, decoding and correctness. The
  file readers, loader, ABI mapping, ISA specialization, kernel and
  processor implementation are trusted boundaries. ELF symbol/segment
  validation and hashing bind the checked image to the archive.
- An independent Python oracle uses exact integer and rational
  arithmetic. The Lean execution harness replays the linked words,
  verifying results, return address, preserved registers, array contents
  and canaries, and no device effects. For every nonempty loop row it
  tests rejection of the last unmapped element. This is model testing,
  not hardware testing.
- The separate fresh kernel replay checks the compiled proof module
  and its dependencies. A negative control mutates the first instruction
  of every function, and the kernel rejects each exact encoding proof.
- Units and error limits apply to the discrete model; quantization
  floor/ceil/nearest are exact given supplied binary32 words. The historical
  [error budget](../rv32/glide/CHAIN.md#error-budget-for-reviewers) concerns
  a composed sampled route under explicit quantization and performance-model
  premises. It does not establish physical accuracy or terrain completeness.
- Earlier [WAMR differential and host checks](../rv32/glide/README.md)
  for the identical routine bytes are historical evidence; their full
  Horizon-integrated harness is not required by the standalone build.
  The old evidence is tied to its own original source commit and image,
  not automatically to this repackaged proof source or any new firmware.

## Not claimed

No proof of the caller building admitted inputs, physical airspeed or
wind estimates, terrain coverage between samples, flight-model adequacy,
sensor drivers, task interleavings, UI, timing on silicon, whole Horizon
firmware or authorization for flight. The current target is RV32 with
ILP32F ABI and the specified machine model, not every architecture.
The library is independently buildable without an Arduino environment;
it must be rechecked in a new application's final link.
