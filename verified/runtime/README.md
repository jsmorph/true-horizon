# Shadow airport chooser

This experiment runs the LeanExe chooser inside a staged copy of Horizon's
panel. Use simulated inputs only. Both stock `glide::Chooser` instances keep
control of the display, alerts and guidance. No active replacement switch exists.
The extra work still consumes memory and frame time, and a platform fault could
affect the whole panel.

## Run on a desktop

From the repository root on x86-64 Linux, use Bash, Make, Git, Python 3, GCC
with C++17 and Node 22 or newer.

| Command | Checks |
| --- | --- |
| `make -C verified runtime-wasm` | Use the pinned distribution file, check the adapter and run Horizon's desktop renderer in shadow mode. No Lean rebuild. |
| `make -C verified runtime-bench` | Rebuild and prove the chooser, compare its bytes, generate C, replay both paths and time full sweeps. |
| `make -C verified runtime` | Run the proof, comparisons and benchmark, then exercise both backends in the renderer. |

For the second and third commands follow the [Lean setup](../README.md#reproduce-the-checks).
The first run fetches [WAMR 2.4.0](https://github.com/wasm-micro-runtime/wasm-micro-runtime/tree/47c7c85ac21f240a878026af603e032065d183fb).
Set `WAMR_DIR` to an absolute path to a clean checkout at that revision to
reuse it. The build selects the classic interpreter with no WASI or native imports.

[stage.py](stage.py) copies tracked panel sources, local libraries and renderer
fixtures under `verified/build/runtime/{wasm,native}/`. Each insertion must
match exactly once. Rebuild in a fresh output directory when changing branches.
The original firmware and tests stay untouched.

## Cross-build the ESP32-P4 panel

With Arduino CLI and the [panel profile](../../firmware/panel/sketch.yaml), run
`make -C verified runtime-p4-wasm` or `make -C verified runtime-p4-native`.
Each command runs the chooser proof first. The default uses the Arduino profile.
For an installation that already has the profile's exact ESP32 core and libraries,
set `P4_INSTALLED=1` to use the board identifier from that profile and the staged
libraries directly. `P4_JOBS` defaults to two.

[p4.sh](p4.sh) builds the sketch in the backend's `p4/` directory. The Wasm
build compiles WAMR against the panel SDK and checks for exactly one intact
copy of the chooser in `panel.ino.bin`. These targets only compile. They do
not connect to the board. A bench build reports startup status on serial.
The existing `Q` diagnostic includes a `PANEL SHADOW` line for each chooser
with cumulative counts and the worst observed update in microseconds.
No field IDs, positions or flight records are added to that report.

### Cross-build observations

Arduino CLI 1.6.0, ESP32 core 3.3.4, the profile's ESP32-P4 board settings
and preinstalled library versions produced these whole-sketch sizes with
both diagnostic counters enabled.

| Backend | Program bytes | Global variable bytes |
| --- | ---: | ---: |
| WAMR | 5,474,778 | 195,144 |
| Generated C | 5,403,010 | 191,872 |

These figures exclude dynamic allocations such as the WAMR pool. The board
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
- [Wamr.cpp](Wamr.cpp) initializes one interpreter, checks both export signatures,
  caches the functions and reuses one execution environment. It loads a writable
  copy because WAMR can modify its input. The pool request is 128 KiB and
  the execution stack request is 8 KiB. A failed call disables further calls
  until teardown. The panel task is the only caller.
- [Emit.lean](Emit.lean) decodes the checked bytes and translates with a one-page
  cap. [native.c](native.c) checks the generated status and copies all three
  result registers before any further call. This backend also requires one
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

The C++ implementation of those operations, floating-point inputs, navigation
data, WAMR, the C printer, compiler, linker and board are outside the proof.
The desktop and board image checks require exactly one intact copy of the
chooser. Neither check proves the CPU
executes the modeled semantics. Runtime agreement tests are additional evidence.

## Simulated comparisons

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
