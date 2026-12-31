module
public import Horizon.Range
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Range

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [landField, countNear, glidePoint, rayReach, smoothRay]) compiled :=
  [landField, countNear, glidePoint, rayReach, smoothRay]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Range.compiled.module

end Horizon.Range
