module
public import Horizon.Phase
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Phase

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [tick32, watch, fastEnough, blindRun, evidence, confirmFlight]) compiled :=
  [tick32, watch, fastEnough, blindRun, evidence, confirmFlight]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Phase.compiled.module

end Horizon.Phase
