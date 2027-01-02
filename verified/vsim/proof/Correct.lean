import vsim.proof.InitRows
import vsim.proof.GateRows
import vsim.proof.Spec
open P4 GlideRV
namespace VSIM
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
def InitRule (x y : Words) := Init.output y = initial x
def GateRule (x y : Words) := Gate.output y = Policy.transition x
theorem init_correct (x y : Words) (h : agree Init.size y (Init.rows.foldl Row.update x)) :
    InitRule x y := Init.symbolic x y h
theorem gate_correct (x y : Words) (h : agree Gate.size y (Gate.rows.foldl Row.update x)) :
    GateRule x y := by
  unfold GateRule
  rw [Gate.symbolic x y h]
  simp only [Gate.low,eqw_flag,inv_flag,both_flag,either_flag,pick_flag,bit_flag]
  rfl
end VSIM
