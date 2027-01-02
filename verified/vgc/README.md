# Verified Glide Core (VGC)

**Version 0.1.0: experimental RV32 computational library.** VGC exposes
29 independently specified and machine-proved native routines for
wind-adjusted glide, energy loss, sampled terrain clearance, reachability,
terrain address calculations, landing-site ranking and alert algorithms.

- [Public C interface](include/vgc.h) (ABI 1).
- [Complete component contracts](CONTRACTS.md).
- [Executable assurance statement](ASSURANCE.md).
- [Recorded verification manifest](evidence.json).
- [RV32 library archive](dist/libvgc.a).

The release has no requirement for Horizon types, sensors, screen, storage,
tasks, global variables, Arduino, WAMR or a Lean runtime on the target.
The three scans take caller-owned arrays; the other 26 functions use
register inputs. The target contains 3,380 bytes of code across the 29
entries. There is no atmosphere/TAS conversion, real-world terrain coverage
guarantee, navigation data acquisition or physical alert output in this release.

## Build and verify

Requirements: Linux x86-64; Lean 4.36.0; Git, Bash, Python 3, Make;
Espressif RV32 GCC/binutils (recorded GCC 14.2.0_20250730), available on PATH.
Set `LEANEXE_DIR` to a clean checkout at
`390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34` of exaspec/leanexe (default
`verified/.lake/packages/leanexe`). Optionally set `VGC_CROSS_PREFIX` to
the absolute cross-tool prefix, ending in a hyphen.

From the repository root:

```sh
make -C verified/vgc verify
make -C verified/vgc compare-dist
```

This emits Lean-defined instructions, assembles and archives the release
inventory, links an executable fixture from the archive, and checks
each linked function using Lean. It fresh-replays the proof module, runs
the independent reference cases and checks deliberately changed machine
code for every function. Outputs are in `verified/build/vgc/` (the
fixture ELF is not a bootable firmware). The reusable archive is
`libvgc.a`. The file theorem generator and generated `Linked.lean` are
separate; the latter is in `verified/build/rv32/vgc/proof/`.
`compare-dist` additionally compares the archive to the tracked release.
No board connection, signing or flashing is performed.

To link into another RV32 application, compile with compatible ILP32F
ABI, include `vgc.h`, link `libvgc.a` and preserve the 29 function symbols,
using whole-archive if necessary. Recheck the actual final ELF (not the
source or the standalone proof fixture):

```sh
make -C verified/vgc verify-elf ELF=/absolute/path/to/final.elf
```

This checks the full release inventory, exact code bytes and linked
addresses. A client using only a subset may not label its complete
application "verified"; the full-inventory checker intentionally rejects
missing routines. The application must establish the public input domains
and safely consume outputs. If another ISA is needed, port the
implementation and redo its executable proofs.

## Structure

The [Lean emitter](../rv32/glide/Emit.lean), integer programs and
specifications remain in the existing `rv32/glide` directory: one
source of truth, not copied source. `proof/` contains the independent
ELF reader; `tools/` contains build, proof, validation and evidence
scripts; `tests/` contains exact-integer/rational reference tests and
execution of the linked bytes in the machine model. The original
Horizon-linked proof work remains in `rv32/glide` and is not part of
this standalone claim.

## Licence and scope

VGC is part of the GPL-3.0 software in this repository. The standalone
library is an engineering artifact for simulated/testing use. Its
verification is not operational authorization, certification, or a
claim that aircraft performance, terrain data or the host application
are correct.

## Horizon integration and hardware-free demonstration

The [Horizon integration record](HORIZON.md) describes the complete
ESP32-P4 panel application linking this release and the independent
flash and direct-call checks. The [desktop demo](sim/README.md) runs
the actual panel renderer and flight model with the exact VGC
instruction bytes; it is not a whole-device emulator.
