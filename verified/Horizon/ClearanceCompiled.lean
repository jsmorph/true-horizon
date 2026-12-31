module
public import Horizon.Clearance
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Clearance

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [ceiling5, arriving, floor42, buffers, recoveryHeight, pullGain]) compiled :=
  [ceiling5, arriving, floor42, buffers, recoveryHeight, pullGain]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Clearance.compiled.module

end Horizon.Clearance
