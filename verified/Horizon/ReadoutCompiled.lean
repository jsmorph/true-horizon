module
public import Horizon.Readout
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Readout

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [higherFloor, modeFlags, turnFloor, steering]) compiled :=
  [higherFloor, modeFlags, turnFloor, steering]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Readout.compiled.module

end Horizon.Readout
