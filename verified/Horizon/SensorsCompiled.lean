module
public import Horizon.Sensors
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Sensors

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [correctHeading, referenceStep, taxi, streamLost, repeats, stuck]) compiled :=
  [rotate, correctHeading, referenceStep, taxi, streamLost, repeats, stuck]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Sensors.compiled.module

end Horizon.Sensors
