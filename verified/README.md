# Experimental True Horizon calculations

Start with [dist/chooser.wasm](dist/chooser.wasm). Its only flight exports are
`offer` and `settle`. [dist/horizon.wasm](dist/horizon.wasm) expands that same
interface to 34 flight calculations and decisions.
See [parity experiments](PARITY.md) for the additional verified binaries,
requirements, counterexamples and replay instructions.
It runs separately from the panel. No firmware, sensor driver, display, or aircraft
control is changed. Use simulated inputs. These are proposed requirements for review,
with no claim of flight suitability, certification or equivalence to all of True Horizon.

The program takes integer words, has no host imports or start function, and passes
state explicitly. The companion [IMU project](https://github.com/jsmorph/imu/tree/f184377aaf8ab6288cc94a53ad41b8ed9545a82e)
provides a separate floating-point fusion module. Lake pins both dependencies.

## Reproduce the checks

Use the toolchain in [lean-toolchain](lean-toolchain), Git, Bash, Make, C++17,
Python 3.11+ and Node 22+. Run from the repository root. The first build downloads
the pinned packages and checks a substantial LeanExe proof dependency graph.
Allow ample disk space and time. To prefetch just the relevant Mathlib cache
and its dependencies, run `make -C verified cache` before the first build.

To check just the airport chooser, including its exact compiled bytes, run
`make -C verified chooser`. This checks [Chooser.lean](checks/Chooser.lean) and
replays the same synthetic frames as the full program. To check all modules
and the IMU dependency, run `make -C verified check`.

This builds the checked definitions, emits fresh binaries under `build/`, checks
[file theorems](checks/File.lean) about those exact bytes, compares them with the
committed binaries, checks the pinned fusion file and its bridge, and exercises the
binaries on synthetic inputs. A failure stops the check. No release artifact is
overwritten. `make -C verified source` checks the source alone. For a separate
LeanChecker replay of this package's modules run `make -C verified recheck`.

To change a rule, edit its specification and implementation together, run
`make -C verified compile`, then `make -C verified verify`. If only the final
byte comparison differs, review the change, update the copy in `dist/` and rerun
the full check. Keep the baseline replay independent of the new chooser's history.

## What the proof covers

1. The source modules state requirements over natural numbers, integer bounds,
   input lists and timed state transitions. Their proofs cover every input
   satisfying the stated premises. [Source.lean](checks/Source.lean) audits all
   their declarations for dependencies beyond `propext`, `Classical.choice`
   and `Quot.sound`.
2. [Chooser.lean](Horizon/Chooser.lean) and
   [Interface.lean](Horizon/Interface.lean) specify each function's name, index,
   parameter and result types and exact scalar meaning. [Compiled.lean](Horizon/Compiled.lean)
   invokes LeanExe. [Checked.lean](Horizon/Checked.lean) proves that this concrete
   module implements the interface. For any input words and host store, the
   modeled call returns the Lean result without trapping or changing the store.
   Arithmetic guarantees about physical units require the additional source bounds.
3. [Behavior.lean](Horizon/Behavior.lean) composes calls into representative
   obligations for each stage. In particular, an arbitrary-length sequence of
   `offer` calls followed by `settle` must return an eligible field with a
   nonnegative margin whenever one exists. It also connects the recovery bound,
   warning priority, passage intersection and withheld correction to actual calls.
4. [Certificate.lean](Horizon/Certificate.lean) applies the contract to every
   successful decoding and excludes a second different encoding of the same
   module by the same encoder. [File.lean](checks/File.lean) proves encoding,
   decoding, binary validity and
   representation of both the interface and those behaviors by the emitted file.
   [Fusion.lean](checks/Fusion.lean) checks the separately pinned fusion bytes,
   audits the upstream entry theorems, and proves how the clock and retained state
   relate to propagation and observation success.

The trusted boundaries include the specification choices, Lean kernel, imported
dependencies and their tooling, reading files, runtime implementation, clocks,
units, input bounds, model validity, and adapter. The tests exercise real runtimes.
The proofs use LeanExe's model of Wasm. Neither establishes sensor accuracy, a
hardware deadline or safe operation of a complete aircraft system.

## Try the chooser

Run this example in Node as an ES module from this directory.

```js
import {readFileSync} from "node:fs";
import {openChooser} from "./chooser.mjs";
const core = openChooser(readFileSync("dist/chooser.wasm"));
const rows = [
  {id: 1, marginFt: -50, surfaceRank: 2, lengthRank: 3},
  {id: 2, marginFt: 100, surfaceRank: 2, lengthRank: 2},
];
console.log(core.choose(rows, 2000, [1,0,0])); // [2, 0, 0]
```

The incumbent's preference cannot make a negative raw margin count as positive.
This example has no information about terrain. A nonnegative supplied margin
alone cannot establish terrain clearance or runway suitability.

See [SPEC.md](SPEC.md) for the numerical domains and deliberate policy choices,
[host.mjs](host.mjs) for the unverified adapter, and
[replay.mjs](checks/replay.mjs) for executable examples. The signatures in
[Interface.lean](Horizon/Interface.lean) are the binding function inventory.

## Observations at the fork point

The comparison headers come from [c05705e](https://github.com/jsmorph/true-horizon/tree/c05705e7812374ef033936d2d0329f3da4ddb393).
The chooser and full-module tests run the C++ baseline and Wasm with separate
histories. No flight records are used.

| Synthetic check | Observed result |
| --- | --- |
| 33 chooser frames with two input orders, exclusion and a no-terrain sweep | Baseline missed 16 nonnegative alternatives. Each Wasm file missed zero. |
| 500 altitude frames, 5324 escape combinations and 2880 traffic encounters | All 8704 matched the baseline. |
| Pure roll with 250 ms of simulated delay, 751 available projections | Maximum absolute bank error at display time was 3.740267° before projection and 0.009346° after projection. |

This last result concerns one simulated axis with no gyro bias. It does not
measure execution time, heading performance or accuracy on real flight data.
For that fixture the projection adds at most 0.009525° to the initial error
given the stated rate uncertainty. Code converting the quaternion to bank
and quantizing samples is outside the proof.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| chooser.wasm | 2407 | `ed478a6e212aa81d22d6423a76b3c01c1b4dfc46c9f48602f39dc5845e62f9f0` |
| horizon.wasm | 8978 | `8c6731edd5caadb45d5941f34335d82024aaf8a6ea35214d2281030e8b99637e` |

The hashes identify this revision for convenience. The Lean proofs use
the actual bytes. Update this table when changing either file.
