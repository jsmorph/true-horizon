module
public import Horizon.Radial
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Radial

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [root32, planarRange, windForward]) compiled :=
  [rootBit, rootFour, root32, planarRange, windForward]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Radial.compiled.module

end Horizon.Radial
