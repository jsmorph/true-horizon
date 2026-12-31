module
public import Horizon.Alerts
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Alerts

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [qualify, recovery, prefer, flightCaution, displayCause]) compiled :=
  [qualify, recovery, prefer, flightCaution, displayCause]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Alerts.compiled.module

end Horizon.Alerts
