module
public import Horizon.Tiles
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon.Tiles

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1) (exports := [retryChunk, tileAddress, parentCell, tileSample]) compiled :=
  [tick32, retryChunk, tileAddress, parentCell, tileSample]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.Tiles.compiled.module

end Horizon.Tiles
