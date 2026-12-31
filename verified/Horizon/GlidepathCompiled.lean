module
public import Horizon.Glidepath
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Glidepath

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [dotMargin, pathJump, pathWatch]) compiled :=
  [dotMargin, pathJump, watchAge, pathWatch]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Glidepath.compiled.module

end Horizon.Glidepath
