module
public import Horizon.Glide
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Airport

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

verified_compile (pages := 1) (cap := 1) (exports := [offer, settle]) compiled :=
  [adjusted, band, rankAbove, offer, settle]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Airport.compiled.module

end Horizon.Airport
