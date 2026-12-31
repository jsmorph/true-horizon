module
public import Horizon
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section
namespace Horizon

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

verified_compile (pages := 1) (cap := 1)
  (exports := [offer, settle, altitude, escape, profile, interpolate,
   table, runway, phase, margins, loss, glideBudget,
   corridor, costs, windRate, threat, live, banner,
   permissions, lateral, vertical, sequenceLeg, fixFloor, minimums,
   passage, attitude, epoch, rotate, correctHeading, project,
   trafficLatch, pathCaution, cover, finishCover]) compiled :=
  [adjusted, band, rankAbove, offer, settle, altitude,
   escape, profile, interpolate, table, runway, phase,
   margins, loss, glideBudget, corridor, costs, windRate,
   horizontal, threat, live, banner, permissions, lateral,
   vertical, sequenceLeg, fixFloor, minimums, passage, attitude,
   epoch, rotate, correctHeading, project, trafficLatch, pathCaution,
   cover, finishCover]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Horizon.compiled.module

end Horizon
