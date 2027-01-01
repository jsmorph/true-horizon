module
public import Horizon.Stepper
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Stepper

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [activate, moveLeg, legMemory, holdRule]) compiled :=
  [activate, moveLeg, legMemory, holdRule]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Stepper.compiled.module

end Horizon.Stepper
