module
public import Horizon.Approach
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Approach

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [fixAction, courseDone, missedPoint, holdStep, approachTarget, resolveLeg]) compiled :=
  [fixAction, courseDone, missedPoint, holdStep, approachTarget, resolveLeg]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Approach.compiled.module

end Horizon.Approach
