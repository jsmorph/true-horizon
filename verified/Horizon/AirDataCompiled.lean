module
public import Horizon.AirData
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.AirData

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [seedSpeed, windAxis, windUsable, headingSource, seedWind]) compiled :=
  [seedSpeed, windAxis, windSquare, windUsable, headingSource, seedWind]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.AirData.compiled.module

end Horizon.AirData
