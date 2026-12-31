module
public import Horizon.Offset
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Offset

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [updateCov, predictCov, driftRate, roundCov]) compiled :=
  [updateCov, predictCov, driftRate, covUp, roundCov]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Offset.compiled.module

end Horizon.Offset
