import vsim.pair.PairInitRows
import vsim.pair.PairStepRows
import vsim.pair.proof.Spec
open P4 GlideRV
namespace VSIM.Pair
set_option maxHeartbeats 9000000
set_option maxRecDepth 48000

theorem init_correct (x y : Words)
    (h : agree PairInit.size y (PairInit.rows.foldl Row.update x)) : ResetRule x y :=
  PairInit.symbolic x y h

theorem step_correct (x y : Words)
    (h : agree PairStep.size y (PairStep.rows.foldl Row.update x)) : StepRule x y := by
  change PairStep.output y = transition x
  rw [PairStep.symbolic x y h]
  simp only [PairStep.low,eqw_flag,inv_flag,both_flag,either_flag,pick_flag,bit_flag]
  simp only [either]
  rfl
end VSIM.Pair
