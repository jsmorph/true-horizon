# Horizon with Verified Glide Core

## For Horizon developers

VGC (Verified Glide Core) is an alternative computational engine for
Horizon’s glide functions, not a replacement flight instrument or a new
terrain database. The experiment retains Horizon's navigation, terrain
reader, worker scheduling, panel logic, renderer and simulator. It changes
specific calculations behind the existing glide interface.

| Familiar Horizon area | What changes in the VGC build |
| --- | --- |
| `Glide.h`: flight model and wind | Horizon supplies its TAS, bearing, configuration and wind; VGC computes fixed-point ground progress, turn/speed loss and energy available. |
| `Glide.h` / `Terrain.h`: glide area and fields | Horizon samples terrain and supplies height/distance codes; VGC computes sampled clearance, reach and margin. Missing terrain is unjudged, not assumed clear. |
| Field selection and alerts | VGC computes ranking, thresholds, filtering and latch transitions. Horizon retains the enclosing state, presentation and alert dispatch. |
| Other navigation, sensor, UI and simulator functionality | Remains Horizon. |

In the normal VGC integration the stock tree under `firmware/panel/`
is not modified. The staging script
[`rv32/glide/stage.py`](../rv32/glide/stage.py) generates a panel variant
under `verified/build/core/glide/firmware/panel/`.
The adapter [`Kernel.h`](../rv32/glide/Kernel.h) converts and passes
inputs to [`vgc.h`](include/vgc.h); the P4 build links
[`libvgc.a`](dist/libvgc.a). VGC is **native RISC-V code**, not a
WebAssembly interpreter. WAMR is retained independently in the experimental
integration for reference/shadow comparisons; the VGC library itself
requires no runtime.

The difference from ordinary test-only integration is that VGC's exact
linked machine instructions have proofs against explicit integer
[contracts](CONTRACTS.md), not just tests of the programming-language
source. Those proofs cover the component's entry-to-return behavior under
the documented assumptions. They do not certify Horizon, its sensor or
terrain data, its C++ caller, or flight operations.

**Where to start:** [build and reproduce](#build-and-reproduce),
[benchmark versus stock Horizon](bench/README.md),
[hardware-free desktop demo](sim/README.md), and
[VGC itself](README.md). The comparison fixtures below demonstrate both
the more conservative missing-data behavior and numerical differences.

## Integration statement

Horizon can be built as a complete ESP32-P4 panel application that
links the released [VGC library](dist/libvgc.a) directly, rather than
assembling another copy of its routines. The stock panel source is
unchanged. The existing staging adapter supplies the [public ABI](include/vgc.h)
to the actual glide worker and screen; WAMR remains the independent
reference for the integrated shadow operations.

For the particular application recorded in [horizon-evidence.json](horizon-evidence.json):

- **29 VGC entry-to-return proofs** are instantiated at the actual linked
  ELF addresses (3,380 machine-code bytes).
- **29 flash-image equality theorems** show the ESP application contains
  the same routine bytes as the linked ELF. Independently, the image
  reader checks chip ID, region bounds, uniqueness and the app digest.
- **74 direct-call transfer checks** cover all 29 exports: the actual
  JAL or AUIPC/JALR sequences in the application image target the
  corresponding verified entry. The Lean `Site`/`LongSite` rules give
  their machine-state transitions. This does not prove the full call
  paths, argument admission or client preconditions. The symbol scanner
  proposes direct calls, not a proof that there are no other calls.
- Both the linked VGC proof module and the app/transfer module passed
  fresh Lean kernel replay. The core [verification statement](ASSURANCE.md)
  and [contracts](CONTRACTS.md) apply without extension.

Neither arbitrary C++ caller code, intertask state, sensor inputs, the
WAMR runtime, nor the complete panel is claimed to be verified by VGC.
The 29 routines have the stated guarantees **on admissible inputs**.
Real terrain and navigation data, aircraft performance, interrupt and
hardware behavior, display interpretation and operating approval are
outside the proof. This is an experimental engineering build, not an
authorized avionics product.

## Build and reproduce

In addition to the [VGC prerequisites](README.md), install Arduino CLI,
the panel's pinned board core and libraries (see
[sketch profile](../../firmware/panel/sketch.yaml)), Node.js, a host C++
compiler, and WAMR 2.4.0 at
`47c7c85ac21f240a878026af603e032065d183fb`. Set `WAMR_DIR` if using an
existing checkout; `P4_INSTALLED=1` selects the preinstalled Arduino
profile settings. From the repository root:

```sh
make -C verified horizon-vgc
```

This builds the complete panel image, checks the archive, embedded Wasm
catalog and final ELF/app identity, replays the linked and app proofs,
compares the host's staged calculations with the reference and runs the
desktop demo checks. For the narrow proof scope, do not use the older
`core-p4-glide` whole-adapter audit as a substitute for this target.

Generated artifacts:

| Path (under `verified/`) | Purpose |
| --- | --- |
| `build/core/glide/p4/panel.ino.elf` | Entire linked panel executable |
| `build/core/glide/p4/panel.ino.bin` | ESP application image |
| `build/core/glide/p4/panel.ino.merged.bin` | Arduino-generated merged image |
| `build/rv32/vgc/proof/Linked.lean` | Machine-level proof roots |
| `build/rv32/vgc/proof/Horizon.lean` | App code equality and direct-transfer roots |
| `build/vgc/horizon-evidence.json` | Newly generated evidence ledger |
| `build/core/vgc-demo/png/` | Actual 1024 × 600 desktop screen captures |

No device is opened or flashed. Every new firmware image must receive
its own identity and linked proof checks.

## Recorded integration results

The 5,575,728-byte application image linked all 29 exports with no
duplication; all 27 exact Wasm images were found. The stock build
completed too (5,398,416-byte app image). Arduino reports 202,140 bytes
of global dynamic memory for the VGC/WAMR build versus 191,776 for stock;
these are build-time reports, not target timing or peak memory
measurements.

The staged host compare harness emitted 16,665 comparison records.
15,369 are calls to the released VGC routines (all reproduced on the
actual linked instruction bytes in Lean's executable machine model);
the other 1,296 are host-level records, not proved machine executions.
The independent 6,804-row oracle was also used for the desktop
instruction interpreter. The earlier stock desktop checks completed
successfully with a sandbox-only temporary-file adapter; the stock
sources were not modified.

The existing synthetic counterexamples in
[`Compare.cpp`](../rv32/glide/Compare.cpp) are reproduced, including:

| Case | Stock | Staged |
| --- | --- | --- |
| Exact zero-margin boundary | 4.9500008 NM | 5.0 NM |
| Missing sampled terrain | 4.9500008 NM | stops at 1.95 NM |
| Field behind missing sample | +600 ft | unjudged |
| Exact margin −1/32768 ft | rounded to 0 | conservative −0.01 ft |
| Only field has unknown margin | index 0 | no candidate |

These are controlled examples against the stated numerical and
missing-data rules, not claims about real aircraft or routes.

## Demonstrating without hardware

See [desktop demo](sim/README.md). The same staged Horizon renderer
and actual flight model run in a native host executable. The 29 public
glide routines execute a bounded RV32 instruction interpreter loaded
from the final ELF, not a rewritten glide algorithm. The demo's
simulation infrastructure is tested, not formally proved; the panel's
target-only publication and dwell dispatcher have host substitutes
(the dwell state is checked against WAMR). There is no full ESP32-P4
peripheral or scheduling emulation.
