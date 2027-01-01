module
public import Horizon.Junction
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Junction

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [legBearing, turnGap, leadWindow]) compiled :=
  [legBearing, turnGap, leadWindow]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Junction.compiled.module

end Horizon.Junction
