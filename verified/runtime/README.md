# Shadow calculations in Horizon

WAMR is the reference implementation for all 27 integer Wasm modules in a
staged copy of Horizon. Use simulated inputs only. The stock panel keeps
control of the display, alerts and guidance in the shadow targets below.
The separate [P4 dwell build](../rv32/README.md) gives the native block control
of one alert decision and proves its linked instructions through branch selection.
The extra work still consumes memory and frame time, and a platform fault could
affect the whole panel.

## Run on a desktop

From the repository root on x86-64 Linux, use Bash, Make, Git, Python 3, GCC
with C++17 and Node 22 or newer. The full targets use Python 3.11+.

| Command | Checks |
| --- | --- |
| `make -C verified core-wasm` | Replay every export in WAMR, verify embedded bytes and run the staged desktop panel. No Lean rebuild. |
| `make -C verified core-verify` | Rebuild all 27 Wasm files, check file and Clight theorems, compare with pinned bytes and generate C. |
| `make -C verified core` | Run those proofs, compare WAMR with generated C and Node, and exercise WAMR, native and paired panels. |
| `make -C verified core-x86` | Prove the exact object and linked execution of the alternate-field timer on modeled Linux x86-64. |
| `make -C verified core-x86-layout` | Generate all 27 Linux x86-64 commands, check their ELF layout and link preservation, and run the same startup probes. |
| `make -C verified runtime-wasm` | Use the pinned distribution file, check the adapter and run Horizon's desktop renderer in shadow mode. No Lean rebuild. |
| `make -C verified runtime-bench` | Rebuild and prove the chooser, compare its bytes, generate C, replay both paths and time full sweeps. |
| `make -C verified runtime` | Run the proof, comparisons and benchmark, then exercise both backends in the renderer. |

For proof targets follow the [Lean setup](../README.md#reproduce-the-checks).
The first run fetches [WAMR 2.4.0](https://github.com/wasm-micro-runtime/wasm-micro-runtime/tree/47c7c85ac21f240a878026af603e032065d183fb).
Set `WAMR_DIR` to an absolute path to a clean checkout at that revision to
reuse it. The build selects the classic interpreter with no WASI or native imports.

[stage.py](stage.py) copies tracked panel sources, local libraries and renderer
fixtures under `verified/build/core/{wasm,native,paired}/` or the smaller
`verified/build/runtime/` tree. The build checks the number of occurrences
of each insertion point. Rebuild in a fresh output directory when changing branches.
The original firmware and tests stay untouched.

## Coverage and replay

[The catalogue](catalog.py) reads each formal `Entry`, including argument and
result counts, and checks the exact module inventory and [pins](modules.sha256).
The generated `Catalog.h` gives each binding an `Op` and a fixed-size word ABI.
For example, after successful startup, a call to the reference backend can use

```cpp
uint64_t elapsed[1];
bool ok = engine.call<chooserShadow::Op::phase_tick32>({0xffffff00u, 0x100u}, elapsed);
```

Use the output only when the call succeeds. Use one panel task. WAMR checks
every argument and result type. A successful boot in the full panel also
runs an independently generated [known-answer check](probes.mjs) per binding.
There are 140 bindings for 137 operations. The chooser and heading correction
also occur in other files. The separate IMU fusion project is outside this ABI.

In paired mode [Backend.h](Backend.h) submits identical inputs to WAMR
and the generated C function. It returns WAMR's words only on exact agreement
and disables the pair on failure. This costs additional memory and time.
The `CORE` diagnostic on the panel reports startup checks, faults, observations,
differences and skips. It contains no flight data.

The following observers run in the staged panel. Other operations are callable,
boot-tested and covered by desktop replay. They still need individual adapters
to consume real frame inputs. In particular, the JavaScript route controller
has not been ported to the sketch.

| Panel site | Comparisons |
| --- | --- |
| GlideScreen | Both choosers, candidate identity and dwell, notices already made since declaration |
| AirFeed | Source selection using the panel's time since the pod became healthy |
| PanelActions and AirFeed | Independent flight evidence and confirmation, including drive and feed resets |
| TrafficView | Advisory decision from relative motion and independent alert timers per simulated or live track |
| FlightDirector | Escape choice and turn side |
| Approach | Turn lead and hold dimensions |

[PanelCore.h](PanelCore.h) rounds speeds to tenths of knots for flight state,
to knots for encounter velocity and to milliknots for turns. It rounds encounter
position to hundredths of a nautical mile, height to feet and rate to feet per
minute. Escape margins are floored to sixteenths of a foot. Turn and hold
comparisons allow 0.00005 NM for lead, 0.0002 NM for leg length and 0.00001 NM
for width. Those are diagnostic tolerances. Differences can be caused by input
rounding or deliberate changes of specification. Inspect a reproducer before
classifying any difference as a defect.

[Replay](replay.sh) captures only synthetic calls, including nested procedure
calls. Each record has a little-endian 32-bit operation index followed by the
input and expected result words as raw 64-bit integers. [Replay.cpp](Replay.cpp)
requires every binding in **each** pass, fails on a trap, truncated record or
word mismatch, and reports WAMR pool use. The runner removes the capture on
exit. The engineering fixtures and [word stress cases](vectors.mjs) are separate.
Stress cases outside theorem bounds only test the ABI and execution engines.

## Cross-build the ESP32-P4 panel

With Arduino CLI and the [panel profile](../../firmware/panel/sketch.yaml), run
`make -C verified core-p4-wasm`, `core-p4-native` or `core-p4-paired` for
all modules. These targets require the full file and Clight checks first.
Use `runtime-p4-wasm` or `runtime-p4-native` for just the proved chooser. The default uses the Arduino profile.
For an installation that already has the profile's exact ESP32 core and libraries,
set `P4_INSTALLED=1` to use the board identifier from that profile and the staged
libraries directly. `P4_JOBS` defaults to two.

[p4.sh](p4.sh) builds the sketch in the backend's `p4/` directory. The Wasm
build compiles WAMR against the panel SDK and checks for exactly one intact
copy of each selected module in `panel.ino.bin`. These targets only compile. They do
not connect to the board. A bench build reports startup status on serial.
The existing `Q` diagnostic includes a `PANEL SHADOW` line for each chooser
with cumulative counts and the worst observed update in microseconds.
No field IDs, positions or flight records are added to that report.

### Cross-build observations

Arduino CLI 1.6.0, ESP32 core 3.3.4, the profile's ESP32-P4 board settings
and preinstalled library versions produced these whole-sketch sizes.
The WAMR-only and paired images each contained exactly one copy of every
pinned module.

| Full panel backend | Program bytes | Global variable bytes |
| --- | ---: | ---: |
| WAMR | 5,552,664 | 193,908 |
| Generated C | 5,453,294 | 192,732 |
| Paired | 5,587,094 | 194,584 |

These figures exclude dynamic allocations such as the WAMR pool and the
12 KiB of contact histories and reported-field bits allocated at startup. The board
has not been run in this experiment. Startup, free memory, worst-case execution
time, task stack and interference with rendering still need bench measurements.

## What runs

- After `stepGlide` calls each stock chooser, [Shadow.h](Shadow.h) receives the
  same fresh result, tick, exclusion and baseline index. A declaration resets
  the alternate history. The baseline choice only feeds the difference counters.
- For each supplied airport the adapter uses its table index plus one, resolves
  the current incumbent, reads Horizon's runway ranks and floors the margin to
  sixteenths of a foot. Zero means absent. A missing airport or the explicit
  `-99999` margin is an unavailable slot. Other nonfinite or out-of-range
  margins, bad indices, duplicate usable airports and invalid counts reject
  the frame. Accepted margins span −65536 through +65536 ft.
- The adapter calls `offer` once per usable slot, including an excluded airport,
  then `settle` once. The selected row keeps its original panel index.
  A successful empty result has index −1. An error increments its own counter
  and clears the affected history. Partial results never carry over.
- Each history extends the wrapping millisecond counter independently. As a
  proposed policy, a change of exclusion or an observation gap of 5000 ms or
  more restarts selection. This uses the panel's freshness interval. It assumes
  less than one 32-bit wrap between observations and a new history on reboot.
  The challenger needs 3000 ms of dwell within a history.
- [Wamr.cpp](Wamr.cpp) initializes one interpreter, checks export signatures,
  caches the functions and reuses one execution environment per module. It loads
  writable copies because WAMR can modify its input. The pool request is 128 KiB
  for just the chooser and 960 KiB for the full set. Each module requests an
  8 KiB execution stack. The pool and the full panel's timer histories use
  Horizon's PSRAM allocator at startup, with its usual malloc fallback. A failed call disables further calls
  until teardown. The panel task is the only caller.
- [Emit.lean](Emit.lean) decodes the checked bytes and translates with a one-page
  cap. [native.c](native.c) includes generated dispatch that checks status
  and copies each result before any further call. This backend also requires one
  caller. The generated source is disposable build output.

## Verification boundary

[Chooser.lean](../checks/Chooser.lean) checks the actual Wasm file. Its
`panel_selection` theorem composes the decoded module's calls with the
[slot model](../Horizon/Shadow.lean). Given any eligible nonnegative slot, the
returned ID corresponds to an eligible nonnegative slot in the original list.
The model covers rational margins with a positive denominator, the floor
operation, unavailable rows, ID encoding and current-frame incumbent lookup.
`extend_clock` proves the modular subtraction and 64-bit extension for fresh
samples while the sum fits. `chooserNative` connects decoding those same bytes
to the LeanExe Clight translation and both export implementation theorems.

[prove.py](prove.py) regenerates the Wasm files from the compiled Lean constants.
It checks the file theorems, final-path and sequencing compositions, then
generates `build/core/Native.lean` with a theorem for each module. These use
the decoder round trip, translation equality and `NativeImpl` for each exported
calculation. An axiom audit permits only `propext`, `Classical.choice` and
`Quot.sound`. Set `PROOF_JOBS=1` to check one file at a time.

The C++ implementation of those operations, floating-point inputs, navigation
data, WAMR, the C printer, compiler, linker and board are outside the proof.
WAMR builds check for exactly one intact copy of each selected Wasm file
in the desktop or board image. This checks embedding. The Clight result
does not prove execution of printed C or ESP32-P4 instructions. Runtime agreement tests are additional evidence.

### Linux x86-64

[link.py](link.py) calls LeanExe's direct x86 object compiler on the same
rebuilt Wasm files and links each object with its command-line driver. The
generated `build/x86/Installed.lean` checks the ELF layout against the source
module's descriptor and reconstructed image. It proves preservation of the
code and descriptor in the file-backed load segments of each linked executable.
These theorems alone leave the equality of the object text to the compiled
instruction image as an explicit obligation. They do not establish behavior
of the commands. The independent probes exercise the command-line interface.
Rebuild and rerun proofs for each toolchain or binary change.

The single-calculation `core-x86` target takes **betterDwell** through the additional
steps. [BetterObject.lean](BetterObject.lean) checks the instruction decoder
and compiler image and proves that compiling the exact Wasm produces the
exact object file. [BetterX86.lean](BetterX86.lean) connects this result to
the linked executable. Its `execution` theorem identifies the installed code,
parsed descriptor and exported entry. For every six-word input, under
LeanExe's modeled Linux x86-64 caller conditions with six available slots,
480 bytes of stack and at least 480 bytes of budget, the guest returns status
zero and the three specified words with unchanged Wasm store. For age below
5000 and elapsed time below 2³² the result satisfies `DwellRule`. A budget
below 480 gives status 4 and no result words. The bound concerns the guest
entry only. The C driver, argument parsing, actual OS, loader and hardware
remain outside this claim. The 26 other commands have only the layout and
link checks at this level. Neither x86 target proves the P4 instructions.

The direct targets use LeanExe's pinned x86 dependencies and require a
substantial additional proof build. To exercise the linked command after a
successful proof, run from `verified/`

```sh
build/x86/better betterDwell 1 4000 1000 2 0 0
```

The answer `2 0 0` starts candidate 2 at zero age with no notice. Changing
the first argument to 2 instead completes the dwell and returns `0 0 1`.

## Full replay observations

All 140 bindings agreed word for word across Node, WAMR and generated C in
682,648 calls from the comparison suites and 18,760 additional boundary and
seeded random calls. WAMR reported a peak pool allocation of 448,696 bytes on
x86-64 Linux. The [alternate-field regression](../SPEC.md#alternate-field-notices)
exposes two distinct disagreements with the original C++.

The WAMR-only, native and paired desktop runs gave identical counts.
The desktop renderer forces airborne or ground state in several scenes and
simulates a power cycle. The staged tests supply these explicit initial states
to the shadow as well. No computed state is copied back into Horizon. Missing
the power-cycle reset produced 1,750 apparent differences. Adding it left 111,
which disappeared after matching the remaining fixture assignments.

| Panel comparison | Observations | Differences |
| --- | ---: | ---: |
| Air/ground confirmation | 70,649 | 0 |
| Traffic alert dwell | 222,446 | 0 |
| Traffic advisory | 222,122 | 0 |
| Altitude source | 107,913 | 0 |
| Escape direction | 1,121 | 0 |
| Turn lead | 290 | 0 |
| Better-field notice | 168 | 0 |

The regular scenes did not enter a hold. [Panel.cpp](Panel.cpp) exercises
the hold adapter with a separate synthetic hold at the fix. Its additional
tests cover the alternate-field counterexamples, the maximum airport key,
declaration reset, source handover through wrap, alerts at tick zero and reuse
of a contact slot. These tests are separate from the scene counts.

## Chooser-only simulated comparisons

| Input | Observation |
| --- | --- |
| Existing 33-frame replay | Horizon missed a nonnegative alternative 16 times. WAMR and generated C missed zero and matched Node's chosen ID, challenger and start time. |
| 20,000 additional seeded frames | Both backends agreed on the index and history across 139,885 calls each. |
| Desktop panel scenes | 3,940 primary updates and 168 alternate updates. Four primary differences, all after long gaps. No missed nonnegative alternative or rejected frame. |

The gap cases differ from the known [bonus counterexample](../SPEC.md#1-selection-and-performance).
For example, with two short fields at −100 and −1000 ft, Horizon first picks
the former. At 5000 ms the first drops to −8000 ft. Horizon begins a dwell
and keeps it. The shadow history has expired and selects the −1000 ft field.
Both margins are negative. Treat the restart rule as a requirement to review.

[Check.cpp](Check.cpp) also exercises zero, tiny negative margins, invalid
inputs, rollover through a dwell, missing slots, exclusions, failed calls and
invalid outputs. [Bench.cpp](Bench.cpp) times one 12-field update per sample
after warmup. One x86-64 Linux run with GCC 14 and 20,000 samples gave the
following timings in nanoseconds, including adapter overhead for both shadows.

| Backend | Median | 99th percentile |
| --- | ---: | ---: |
| Horizon | 100 | 150 |
| WAMR | 5,248 | 26,761 |
| Generated C | 200 | 351 |

The benchmark excludes startup, terrain search and rendering. Host load affects
these figures, especially the tail. They cannot establish panel deadlines.
Before considering any change of authority, measure serial diagnostics, frame
times, stack and memory headroom on an isolated bench and review disagreements.
