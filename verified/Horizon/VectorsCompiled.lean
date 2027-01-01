module
public import Horizon.Vectors
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Vectors

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [chooseJoin, joinKind, joinOffset, shiftFix]) compiled :=
  [chooseJoin, joinKind, joinOffset, shiftFix]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Vectors.compiled.module

end Horizon.Vectors
