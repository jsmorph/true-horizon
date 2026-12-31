module
public import Horizon.Compiled
public import Horizon.Behavior

@[expose] public section
namespace Horizon

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem interface : Interface compiled.module := by
  refine ⟨⟨compiled.validity, ?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.offer.pure⟩,
    ⟨?_, ?_, compiled.settle.pure⟩⟩,
    ⟨?_, ?_, compiled.altitude.pure⟩,
    ⟨?_, ?_, compiled.escape.pure⟩,
    ⟨?_, ?_, compiled.profile.pure⟩,
    ⟨?_, ?_, compiled.interpolate.pure⟩,
    ⟨?_, ?_, compiled.table.pure⟩,
    ⟨?_, ?_, compiled.runway.pure⟩,
    ⟨?_, ?_, compiled.phase.pure⟩,
    ⟨?_, ?_, compiled.margins.pure⟩,
    ⟨?_, ?_, compiled.loss.pure⟩,
    ⟨?_, ?_, compiled.glideBudget.pure⟩,
    ⟨?_, ?_, compiled.corridor.pure⟩,
    ⟨?_, ?_, compiled.costs.pure⟩,
    ⟨?_, ?_, compiled.windRate.pure⟩,
    ⟨?_, ?_, compiled.threat.pure⟩,
    ⟨?_, ?_, compiled.live.pure⟩,
    ⟨?_, ?_, compiled.banner.pure⟩,
    ⟨?_, ?_, compiled.permissions.pure⟩,
    ⟨?_, ?_, compiled.lateral.pure⟩,
    ⟨?_, ?_, compiled.vertical.pure⟩,
    ⟨?_, ?_, compiled.sequenceLeg.pure⟩,
    ⟨?_, ?_, compiled.fixFloor.pure⟩,
    ⟨?_, ?_, compiled.minimums.pure⟩,
    ⟨?_, ?_, compiled.passage.pure⟩,
    ⟨?_, ?_, compiled.attitude.pure⟩,
    ⟨?_, ?_, compiled.epoch.pure⟩,
    ⟨?_, ?_, compiled.rotate.pure⟩,
    ⟨?_, ?_, compiled.correctHeading.pure⟩,
    ⟨?_, ?_, compiled.project.pure⟩,
    ⟨?_, ?_, compiled.trafficLatch.pure⟩,
    ⟨?_, ?_, compiled.pathCaution.pure⟩,
    ⟨?_, ?_, compiled.cover.pure⟩,
    ⟨?_, ?_, compiled.finishCover.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

end Horizon
