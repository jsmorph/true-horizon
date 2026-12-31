module
public import Horizon.Descent
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Descent

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [appendLeg, pathProfile, atMinimum, legLength]) compiled :=
  [appendLeg, pathProfile, atMinimum, legLength]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Descent.compiled.module

end Horizon.Descent
