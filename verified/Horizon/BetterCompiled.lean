module
public import Horizon.Better
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Better

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [betterDwell]) compiled :=
  [betterDwell]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Better.compiled.module

end Horizon.Better
