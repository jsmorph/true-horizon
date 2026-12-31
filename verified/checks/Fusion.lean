module
public import Imu.FusionMaster
public import Horizon.Attitude
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon
open Imu.Fusion

-- Keep the clock at the last successful propagation, and the covariance
-- paired with its state. Only observe a successful prediction, at its epoch.
theorem fusion_epoch {x p first last g r z noise : Array Float}
    {dt limit gate : Float} {pred obs : Change}
    (start : Valid x p)
    (advance : PropagationSpec (x,p,first,last,dt,limit) pred)
    (observeAt : pred.stage = 0 →
      ObservationSpec (pred.state,pred.prior,g,r,z,noise,gate,limit) obs)
    (s t n : UInt64) (earlier : s < t) (arrived : t ≤ n) :
    let clock := epoch s t n pred.stage obs.stage
    (clock.2 = 0 → clock.1 = s ∧ pred.state = x ∧ pred.prior = p) ∧
    (clock.2 = 1 → clock.1 = t ∧ obs.state = pred.state ∧ obs.prior = pred.prior) ∧
    (clock.2 ≠ 0 → Valid obs.state obs.prior) ∧
    (clock.2 = 2 → clock.1 = t ∧
       Observed obs pred.state pred.prior g r z noise gate limit) := by
  by_cases ok : pred.stage = 0
  · have h := observeAt ok
    have v := h.next (advance.next start)
    by_cases used : obs.stage = 0
    · simp [epoch, earlier, arrived, ok, used, v, h.2.2 used]
    · obtain ⟨hs,hp⟩ := h.2.1 used
      simp [epoch, earlier, arrived, ok, used, hs, hp, advance.next start]
  · obtain ⟨hs,hp⟩ := advance.2.1 ok
    simp [epoch, earlier, arrived, ok, hs, hp]

file_theorems imu Imu.Fusion.compiled "../.lake/packages/imu/dist/fusion.wasm"
  from Imu.Fusion.compiled.bytes

-- Any successful decoding of the pinned file has the very same call
-- contracts used by fusion_epoch. The upstream heap and size premises apply.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem fusion_artifact (m : Wasm.Module)
    (read : Wasm.Encoding.decode (binary_file% "../.lake/packages/imu/dist/fusion.wasm") = .ok m) :
    Verified.Ready m compiled.tables (Verified.initialHeap compiled.tables) m.initialStore ∧
    Verified.Master m compiled.tables "propagate" compiled.propagate.bound
      (fun v : PropagateArgs => Sized v.1 v.2.1) PropagationSpec ∧
    Verified.Master m compiled.tables "observe" compiled.observe.bound
      ObservationDomain ObservationSpec := by
  have eq := Except.ok.inj (imu_file_decode.symm.trans read)
  subst m
  exact ⟨fusion_ready, propagate_master, observe_master⟩

#print axioms fusion_artifact

open Lean in
run_cmd do
  for n in [``imu_file, ``imu_file_decode, ``fusion_epoch, ``fusion_artifact,
            ``Imu.Fusion.ready_master, ``Imu.Fusion.propagate_master,
            ``Imu.Fusion.observe_master, ``Imu.Fusion.fusion_ready] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Horizon
