module
public import Horizon.Turns
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Turns

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [turnLead, holdSize, holdOut]) compiled :=
  [turnLead, holdSize, holdOut]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Turns.compiled.module

end Horizon.Turns
