module
public import Horizon.Encounter
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Encounter

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [metrics, lowLimits, closest, advisoryTime, reaches]) compiled :=
  [horizontal, threat, metrics, lowLimits, closest, advisoryTime, reaches]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Encounter.compiled.module

end Horizon.Encounter
