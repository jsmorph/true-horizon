module
public import Horizon.Passage
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Passage

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [linePass, arcPass, interceptPass, altitudePass, holdGates]) compiled :=
  [linePass, arcPass, interceptPass, altitudePass, holdGates]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Passage.compiled.module

end Horizon.Passage
