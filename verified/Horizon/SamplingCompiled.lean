module
public import Horizon.Sampling
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Sampling

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [gridCell, sampleCell, peakCell]) compiled :=
  [gridCell, gridMix, gridBlend, evenHeight, sampleCell, terrainMax, peakCell]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Sampling.compiled.module

end Horizon.Sampling
