module
public import Horizon.Director
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Director

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [navTurn, bankStep, captureAlt, altitudeRate, vsRate, pathRate]) compiled :=
  [boundWord, navTurn, bankStep, captureAlt, altitudeRate, vsRate, pathRate]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Director.compiled.module

end Horizon.Director
