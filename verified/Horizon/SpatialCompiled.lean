module
public import Horizon.Spatial
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Spatial

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [lonDelta, lonApply, chord2, edgeParity, rayCut]) compiled :=
  [lonDelta, lonApply, squareDiff, chord2, rising, edgeParity, rayCut]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Spatial.compiled.module

end Horizon.Spatial
