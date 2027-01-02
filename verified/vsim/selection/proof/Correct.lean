import vsim.selection.SelectionInitRows
import vsim.selection.SelectionStepRows
import vsim.selection.proof.Spec
open P4 GlideRV
namespace VSIM.Selection
set_option maxHeartbeats 80000000
set_option maxRecDepth 48000

theorem init_correct (x y : Words)
    (h : agree SelectionInit.size y (SelectionInit.rows.foldl Row.update x)) : ResetRule x y :=
  by
    change SelectionInit.output y = initial x
    rw [SelectionInit.symbolic x y h]
    simp only [SelectionInit.low,eqw_flag,either_flag]
    rfl

theorem step_correct (x y : Words)
    (h : agree SelectionStep.size y (SelectionStep.rows.foldl Row.update x)) : StepRule x y := by
  change SelectionStep.output y = transition x
  rw [SelectionStep.symbolic x y h]
  simp only [SelectionStep.low,eqw_flag,inv_flag,both_flag,either_flag,pick_flag,bit_flag]
  try simp only [either]
  rfl
end VSIM.Selection
