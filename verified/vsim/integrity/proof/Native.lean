import vsim.integrity.proof.Correct

open P4 GlideRV
namespace VSIM.Integrity
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def writable (r : Row) := decide (r.d < 21 ∨ 34 ≤ r.d)
def preserved (x y : Words) := ∀ i, 21 ≤ i → i < 34 → y i = x i
theorem event_frame {rs : List Row} {n x y} (scope : rs.all writable = true)
    (size : 34 ≤ n) (h : agree n y (rs.foldl Row.update x)) : preserved x y := by
  intro i lo hi
  rw [h i (Nat.lt_of_lt_of_le hi size)]
  clear h
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true,writable,decide_eq_true_eq] at scope
    rw [List.foldl_cons,ih scope.2,Row.update,put]
    simp [show i ≠ r.d by omega]

def resetLaw (x y : Words) := ResetRule x y ∧ preserved x y
def stepLaw (x y : Words) := StepRule x y ∧ preserved x y
theorem reset_native (x y : Words)
    (h : agree IntegrityInit.size y (IntegrityInit.rows.foldl Row.update x)) : resetLaw x y :=
  ⟨init_correct x y h,event_frame (by decide +kernel) (by decide) h⟩
theorem step_native (x y : Words)
    (h : agree IntegrityStep.size y (IntegrityStep.rows.foldl Row.update x)) : stepLaw x y :=
  ⟨step_correct x y h,event_frame (by decide +kernel) (by decide) h⟩

-- Between calls only the state and the last output are retained. Scratch
-- and the entire input packet can change. The PC and return are real RV32.
def Executed (pc : W) (bytes : List UInt8) (rs : List Row) (n : Nat) (x y : Words) :=
  ∃ (p : Platform) (σ : Nat → W) (code : Code) (s t : State),
    loaded code pc (Dwell.unpack bytes) ∧ s.pc = pc ∧ Address s ∧ Region p (s.x 10) n ∧
    x = view s.mem (s.x 10) ∧ run p σ code (steps rs) s = some t ∧
    agree 21 y (view t.mem (s.x 10))

theorem execution {pc bytes rs n x y law}
    (checked : Checked pc bytes rs n law) (h : Executed pc bytes rs n x y) :
    ∃ z, outputs y = outputs z ∧ law x z := by
  obtain ⟨p,σ,code,s,t,loaded,loc,addr,region,rfl,done,keep⟩ := h
  obtain ⟨u,runU,_,_,ok,_⟩ := checked.2 p σ code s loaded loc addr region
  rw [runU] at done
  cases done
  refine ⟨_,?_,ok⟩
  exact List.map_congr_left (fun i hi => keep i (List.mem_range.mp hi))

structure Program where
  startPC : W
  startBytes : List UInt8
  stepPC : W
  stepBytes : List UInt8
  reset : Checked startPC startBytes IntegrityInit.rows IntegrityInit.size resetLaw
  step : Checked stepPC stepBytes IntegrityStep.rows IntegrityStep.size stepLaw

namespace Program
def init (m : Program) := Executed m.startPC m.startBytes IntegrityInit.rows IntegrityInit.size
def call (m : Program) := Executed m.stepPC m.stepBytes IntegrityStep.rows IntegrityStep.size
theorem initialized {m : Program} {x y} (run : m.init x y) : ResetRule x y := by
  obtain ⟨z,keep,rule,_⟩ := execution m.reset run
  exact keep.trans rule
theorem refines {m : Program} {x y} (run : m.call x y) : StepRule x y := by
  obtain ⟨z,keep,rule,_⟩ := execution m.step run
  exact keep.trans rule

inductive Runs (m : Program) (start : Words) : List Words → Words → Prop
  | nil : m.Runs start [] start
  | push {xs x y} : m.Runs start xs x → m.call x y → m.Runs start (xs ++ [x]) y

end Program
end VSIM.Integrity
