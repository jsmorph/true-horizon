# Experimental True Horizon calculations

Start with [dist/chooser.wasm](dist/chooser.wasm). Its only flight exports are
`offer` and `settle`. [dist/horizon.wasm](dist/horizon.wasm) expands that same
interface to 34 flight calculations and decisions.
Twenty-five small modules add 103 distinct operations and reuse the base heading
correction. See [comparison results](PARITY.md) for the clock-rollover,
traffic and alert-order counterexamples. [Route and sensor comparisons](ROUTES.md)
cover stale guidance, omitted airspace, terrain cell selection, glide reach
and heading uncertainty. [Final approach comparisons](FINAL.md) cover straight
and curved paths, holds, glidepath alerts, terrain fallback and wind initialization.
[Procedure sequencing](SEQUENCING.md) covers commands, turn anticipation,
step transitions and output consistency. [Alternate-field notices](SPEC.md#alternate-field-notices) cover
changes of candidate during dwell and repeated offers. The 27 files expose 137
distinct flight operations through 140 bindings.

The [Verified Glide Core (VGC)](vgc/README.md) packages the 29 native
routines as a standalone RV32 library, with its public interface, proof
and reference test suite. It is independently buildable without the sketch.

The [P4 glide verification statements](rv32/glide/README.md) cover 29
linked native routines for wind, height loss, terrain, reach, field
selection and alerts. The [flight calculation](rv32/glide/PERFORMANCE.md)
starts at binary32 inputs. The [terrain callers](rv32/glide/TERRAIN.md)
cover grid addresses, radial reach and sampled clearance. The
[selection proof](rv32/glide/SELECTION.md) follows the vote to the airport
identifier. The [controller proof](rv32/glide/CONTROLLER.md) runs from a
prepared packet through the dispatch branch. The
[judged update theorem](rv32/glide/OBSERVATION.md) derives the internal
calls from execution under explicit conditions on the copies between
packets. The statements separate
the executable proofs, reference comparisons and open assumptions. Use
`make -C verified core-p4-glide` from the repository root for a staged build.

The [P4 alternate-field build](rv32/README.md) replaces one alert decision
in a staged sketch. Its proof covers the linked machine instructions from
function entry through selection of the alert branch. WAMR is the reference.

The [shadow integration](runtime/README.md) makes every binding available in
an opt-in copy of the panel. Try `make -C verified core-wasm` on x86-64 Linux.
Use `make -C verified core` for the file and Clight proofs and comparisons with
generated C. Only a subset receives live inputs. The stock panel retains all
decisions. Use simulated inputs.
These are proposed requirements for review,
with no claim of flight suitability, certification or equivalence to all of True Horizon.

The program takes integer words, has no host imports or start function, and passes
state explicitly. The companion [IMU project](https://github.com/jsmorph/imu/tree/f184377aaf8ab6288cc94a53ad41b8ed9545a82e)
provides a separate floating-point fusion module. Lake pins both dependencies.

## Reproduce the checks

For a quick comparison using the committed Wasm files and the original
panel headers, run `make -C verified compare`. This needs only Bash, Make,
awk, sed, Node 22+ and a C++17 compiler. It covers flight state, traffic, alerts,
terrain, guidance and heading. `make -C verified parity` rebuilds and proves
these twenty-five files before replaying the same cases. To check just the
procedure controller and its geometry dependencies, run
`make -C verified sequence`.

Use the toolchain in [lean-toolchain](lean-toolchain), Git, Bash, Make, awk, sed, C++17,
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

To change a rule, edit its specification and implementation together. Run
`make -C verified verify` for the base files or `make -C verified parity`
for the extensions. If only the final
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
[Interface.lean](Horizon/Interface.lean) give the base module's signatures.
Each additional binary has its own typed API, behavior theorem and exact
file proof linked in [PARITY.md](PARITY.md), [ROUTES.md](ROUTES.md), [FINAL.md](FINAL.md) or
[SEQUENCING.md](SEQUENCING.md). [FinalPath.lean](checks/FinalPath.lean) also proves
what happens when the decoded track, curve and descent files are used together.
Try the [final leg examples](FINAL.md#try-a-final-leg) with Node.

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
| better.wasm | 1631 | `fedc2d2858acfbc67eb9b372ce91f8d79ad087e3d1f0a53e1f0f9ed6b93d5a0d` |
| phase.wasm | 2372 | `565d2bd0080bb4b989bfd265dbb2e101bde94d8d84344eed3e463bde79e4b6df` |
| encounter.wasm | 2527 | `8fbcfb267731e9240cd90543eba921e693eeb2ef5b5cd732f697d67e6909e2d9` |
| alerts.wasm | 2281 | `cb20f22285a16cfcb7fefc829dc5bd801ab52e5a3879d474bb380eac7e63a0bf` |
| clearance.wasm | 2274 | `6345411e85eccdebec99c1b0b5c40a0d8eca70590c704d392f234e84dd241066` |
| director.wasm | 2041 | `fa8bf81caf10cbe3cde1c08b03fd7c8b0872d74a57c4b463d48f54c060a5a518` |
| sensors.wasm | 2503 | `f16f7b9a08c3b78cf7efd9a02f475dfca58a85abf0ac9f6a9382dd46062c24b1` |
| approach.wasm | 2737 | `5fa5d81b010c922697e76eba50c5a858f0e956291df3b853c1c4bc8d4bd7610d` |
| spatial.wasm | 2035 | `92468d94bc1550b37df2c36247afc78c21d638aad8be10b5c9b9cdd37723eb6d` |
| sampling.wasm | 2023 | `fe8af7ebfa881b1bd48dbfa7acc63776142a7f8ffc786e28c6f40549569d920a` |
| range.wasm | 2111 | `561910ca6e73ba2a92c7ce9de8791c2623e5488b10e40cc17d4e3fecca4b142e` |
| offset.wasm | 1884 | `71feda2a94eb053b8b17a1ca422fc71c083cb53e70a3fffd56304f1b8745d813` |
| track.wasm | 1682 | `7a6cafcf7d4784139ab20aa5245ef30c086cae841981a9eb95cf510ccbfdc21a` |
| radial.wasm | 1770 | `1d3c6af0e4fbf017b26dabf9b6ac00ac269519145b879d7ee6a7896dd9c95dac` |
| curve.wasm | 1859 | `99be4d52654311521ae21c81750de1acf5561b4f246ef6e0f22abe7e7fbe1cf9` |
| descent.wasm | 1962 | `a259446bc4a28b54386d113acc116d9fbfd9358b2d4cb4585db1ff141caaef5a` |
| turns.wasm | 1852 | `89c1786991c5e57842c7e5af59de9b22258431dda7f59717e9972082882ce68e` |
| glidepath.wasm | 2014 | `5d41e3eafe36d754c979bcf8e7edaef31918a32d0f45bfbdc1b07ae842288490` |
| tiles.wasm | 1951 | `d768f3e13e5232c3cc7853f3c88be78200acc160a513bfde07b00d62b38bbab6` |
| airdata.wasm | 2241 | `a67e1ee58af86d15ee24da2b0104290622144de5438e9319c916e926620eebb6` |
| junction.wasm | 1911 | `18f4b37b2403a51f966ce30a05cc59ab349741612420d0f57d5c612cb7ae4bb7` |
| passage.wasm | 2108 | `a874f2a1d03143ceb48c8d1a58f507660f15adc828b610fe88f0d48f24363ca2` |
| stepper.wasm | 2339 | `8c6b04472c31311ab04140bef8cee8c877b1221297e4fbc61b3622606ccfe3f1` |
| vectors.wasm | 1912 | `33fef0cc3a098414a849ba54a2b4bf37a5000f2ace1526821d137eeb73f2566c` |
| readout.wasm | 1804 | `957cbaf5bcad04e886f618aa26b22045a6ab2f2730027b7295107ebda9a55b4f` |

The hashes identify this revision for convenience. The Lean proofs use
the actual bytes. Update this table when changing any artifact.
