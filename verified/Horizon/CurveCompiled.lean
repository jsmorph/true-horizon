module
public import Horizon.Curve
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Curve

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [arcFrame, arcDistance]) compiled :=
  [arcTurn, arcLeft, arcFrame, arcDistance]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Curve.compiled.module

end Horizon.Curve
