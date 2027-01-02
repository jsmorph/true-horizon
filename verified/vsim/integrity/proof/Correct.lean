import vsim.integrity.IntegrityInitRows
import vsim.integrity.IntegrityStepRows
import vsim.integrity.proof.Spec
open P4 GlideRV
namespace VSIM.Integrity
set_option maxHeartbeats 9000000
set_option maxRecDepth 48000

theorem init_correct (x y : Words)
    (h : agree IntegrityInit.size y (IntegrityInit.rows.foldl Row.update x)) : ResetRule x y :=
  by
    change IntegrityInit.output y = initial x
    rw [IntegrityInit.symbolic x y h]
    simp only [IntegrityInit.low,eqw_flag]
    rfl

theorem step_correct (x y : Words)
    (h : agree IntegrityStep.size y (IntegrityStep.rows.foldl Row.update x)) : StepRule x y := by
  change IntegrityStep.output y = transition x
  rw [IntegrityStep.symbolic x y h]
  simp only [IntegrityStep.low,eqw_flag,inv_flag,both_flag,either_flag,pick_flag,bit_flag]
  simp only [either]
  rfl
end VSIM.Integrity
