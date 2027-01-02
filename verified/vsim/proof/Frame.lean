import vsim.proof.Trace
open P4 GlideRV
namespace VSIM
open Policy
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

-- The event itself is read-only, including binding and original receipt.
def writes (r : Row) := decide (r.d < 18 ∨ 41 ≤ r.d)
def keepsEvent (x y : Words) := ∀ i, 18 ≤ i → i < 41 → y i = x i
theorem frame {rs : List Row} {n x y} (scope : rs.all writes = true)
    (size : 41 ≤ n) (h : agree n y (rs.foldl Row.update x)) : keepsEvent x y := by
  intro i lo hi
  rw [h i (Nat.lt_of_lt_of_le hi size)]
  clear h
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true,writes,decide_eq_true_eq] at scope
    rw [List.foldl_cons,ih scope.2,Row.update,put]
    simp [show i ≠ r.d by omega]

theorem Module.protectedInit (m : Module) :
    Checked m.resetPC m.resetBytes Init.rows Init.size (fun x y => InitRule x y ∧ keepsEvent x y) :=
  check m.reset.1 (fun x y h => ⟨init_correct x y h,frame (by decide +kernel) (by decide) h⟩)
theorem Module.protectedStep (m : Module) :
    Checked m.stepPC m.stepBytes Gate.rows Gate.size (fun x y => GateRule x y ∧ keepsEvent x y) :=
  check m.step.1 (fun x y h => ⟨gate_correct x y h,frame (by decide +kernel) (by decide) h⟩)

theorem after_lock {x xs q} (path : Path x xs q) (blocked : x 15 = 1) :
    q 15 = 1 := by
  induction path with
  | nil => exact blocked
  | push _ step ih => simp [(project step).2.2.2.2.1,lock,ih,flag]

theorem no_unlock {m : Module} {x xs q y}
    (trace : m.Trace x xs q) (blocked : x 15 = 1) (step : m.call q y) :
    y 0 = 0 ∧ y 15 = 1 := by
  have b := after_lock (Module.path trace) blocked
  obtain ⟨a,_,_,_,l,_⟩ := project (Module.refines step)
  simp [a,l,allow,admit,eligible,accepted,running,live,lock,b,flag]

theorem timely_bound {x} (r : running x = true) :
    (stamp x 21).us < (stamp x 11).us ∧
    (stamp x 21).us ≤ (stamp x 7).us + 500000 := by
  simp only [running,current,Bool.and_eq_true,Bool.not_eq_true'] at r
  have k := r.1.2
  rw [← Bool.not_eq_true,Time.lt_iff,Time.safe _ _ r.1.1.2] at k
  exact ⟨(Time.lt_iff _ _).mp r.1.1.1.2,Nat.le_of_not_lt k⟩

theorem silence {m : Module} {x y} (step : m.call x y)
    (gap : (stamp x 7).us + 500000 < (stamp x 21).us ∨
      (stamp x 11).us ≤ (stamp x 21).us) :
    y 0 = 0 ∧ y 13 = 0 := by
  have stopped : running x = false := by
    rw [← Bool.not_eq_true]
    intro h
    have := timely_bound h
    omega
  obtain ⟨a,_,g,_⟩ := project (Module.refines step)
  simp [a,g,allow,eligible,generation,admit,ready,continuing,retain,stopped,flag]
end VSIM

#print axioms VSIM.Module.protectedInit
#print axioms VSIM.Module.protectedStep
#print axioms VSIM.no_unlock
#print axioms VSIM.silence
