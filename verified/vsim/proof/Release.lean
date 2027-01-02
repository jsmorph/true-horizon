import vsim.proof.History
open P4 GlideRV
namespace VSIM
open Policy
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

-- Reachability invariant for every issued generation, including subsequent
-- admissions in the same healthy run.
def authorized (x : Words) := x 13 ≠ 0 ∧ bound (x 13) x ∧ owns (x 13) x

theorem grant {x y} (step : GateRule x y) (old : x 14 = 2 → authorized x)
    (pass : admit x = true) : authorized y := by
  obtain ⟨_,s,g,m,l,_⟩ := project step
  obtain ⟨_,k,a,r⟩ := admission_ok pass
  cases e : eligible x
  · have eq : y 13 = x 20 := by simp [g,generation,e,pass]
    unfold authorized
    rw [eq]
    exact issue step pass e
  · obtain ⟨nz,b,owned⟩ := old (by simpa using (Bool.and_eq_true_iff.mp e).2)
    have eq : y 13 = x 13 := by simp [g,generation,e,pass]
    unfold authorized
    rw [eq]
    exact ⟨nz,keeps_bound step b,(continues_iff step b nz).mpr
      ⟨owned,by simp [intact,e,pass]⟩⟩

theorem reachable {b start xs x} (first : InitRule b start) (path : Path start xs x) :
    x 14 = 2 → authorized x := by
  induction path with
  | nil =>
    have h : start 14 = 0 := congrArg (fun l : List W => l[14]!) first
    simp [h]
  | @push xs x y prev step ih =>
    intro ok
    obtain ⟨_,_,g,m,_,_⟩ := project step
    rw [m,mode] at ok
    split at ok
    · rename_i a
      split at ok
      · rename_i r
        exact grant step ih (by simp [admit,a,r])
      · contradiction
    · rename_i a
      split at ok
      · rename_i k
        obtain ⟨nz,b,owned⟩ := ih ok
        have no : admit x = false := by simp [admit,a]
        have eq : y 13 = x 13 := by simp [g,generation,no,k]
        have run := k
        simp only [retain,Bool.and_eq_true] at run
        unfold authorized
        rw [eq]
        exact ⟨nz,keeps_bound step b,(continues_iff step b nz).mpr
          ⟨owned,by simp [intact,eligible,ok,run.1,run.2]⟩⟩
      · contradiction

theorem fields {x y} (step : GateRule x y) :
    y 2 = x 2 ∧ x 6 ≤ y 6 := by
  have id : y 2 = x 2 := congrArg (fun l : List W => l[2]!) step
  have high : y 6 = (if sample x && decide (x 6 < x 25) then x 25 else x 6) :=
    congrArg (fun l : List W => l[6]!) step
  refine ⟨id,?_⟩
  rw [high]
  split
  · rename_i h
    exact UInt32.le_of_lt (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)
  · exact UInt32.le_refl _

theorem stable {start xs x} (path : Path start xs x) :
    x 2 = start 2 ∧ start 6 ≤ x 6 := by
  induction path with
  | nil => exact ⟨rfl,UInt32.le_refl _⟩
  | push _ step ih =>
    exact ⟨(fields step).1.trans ih.1,UInt32.le_trans ih.2 (fields step).2⟩

def original (issued request : Words) := request 34 = issued 2 ∧ request 35 = issued 13 ∧
  request 36 = issued 6 ∧ stamp request 37 = stamp issued 4 ∧ stamp request 39 = stamp issued 11

theorem issuance {x y} (step : GateRule x y) (pass : admit x = true) :
    y 6 ≠ 0 ∧ stamp y 4 = stamp x 21 ∧ stamp y 11 = deadline x := by
  obtain ⟨s,_,a,_⟩ := admission_ok pass
  have lt : x 6 < x 25 := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (show ordered x = true from (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).2)).1
  have h : y 6 = (if sample x && decide (x 6 < x 25) then x 25 else x 6) :=
    congrArg (fun l : List W => l[6]!) step
  simp [s,lt] at h
  have stampEq (i : Nat) : (⟨(Gate.output y)[i]!, (Gate.output y)[i+1]!⟩ : Time) =
      (⟨(transition x)[i]!, (transition x)[i+1]!⟩ : Time) :=
    congrArg (fun l : List W => (⟨l[i]!,l[i+1]!⟩ : Time)) step
  refine ⟨?_,stampEq 4,?_⟩
  · intro z
    rw [← h,z,UInt32.lt_iff_toNat_lt] at lt
    exact Nat.not_lt_zero _ lt
  · exact (stampEq 11).trans (by simp [transition,a,selectT])

theorem receipt_history {b start xs x y between q out}
    (first : InitRule b start) (before : Path start xs x)
    (step : GateRule x y) (sampled : sample x = true) (yes : y 0 = 1)
    (path : Path y between q) (queryStep : GateRule q out)
    (kind : q 19 = 3) (copy : original y q) :
    out 0 = 1 ↔ (∀ e ∈ between, intact e = true) ∧ running q = true ∧
      (stamp x 21).us ≤ (stamp q 21).us ∧ (stamp q 21).us < (deadline x).us := by
  have no : query x = false := by
    have h : x 19 = 1 := by simpa [sample] using sampled
    simp [query,h]
  have pass : admit x = true := by
    rw [(project step).1,allow,no] at yes
    cases k : admit x <;> simp [k,flag] at yes ⊢
  obtain ⟨nz,boundOK,own⟩ := grant step (reachable first before) pass
  obtain ⟨seq,issued,expires⟩ := issuance step pass
  obtain ⟨id,gen,s,i,e⟩ := copy
  have ok : consistent q := ⟨id.trans (stable path).1.symm,by rw [s]; exact seq,
    by rw [s];exact (stable path).2⟩
  rw [use_iff path boundOK nz own queryStep kind ok gen,i,e,issued,expires]

-- Separate the bit-vector computation from the physical time inequalities.
theorem span_exact {t x} (h : span t x = true) :
    t.us + 200000 ≤ (stamp x 26).us := by
  simp only [span,Bool.and_eq_true,Bool.not_eq_true'] at h
  have ok := Time.safe _ _ h.1
  have p := h.2
  rw [← Bool.not_eq_true,Time.lt_iff,ok] at p
  exact Nat.le_of_not_lt p

theorem valid_age {x} (h : dates x = true) :
    (stamp x 21).us < (stamp x 26).us + 1500000 ∧
    (stamp x 21).us < (stamp x 32).us := by
  simp only [dates,Bool.and_eq_true,Bool.not_eq_true'] at h
  have ok := Time.safe _ _ h.1.2
  have p := Time.lt_iff _ _ |>.mp h.2
  have m (a b : Time) : (minT a b).us = min a.us b.us := by
    unfold minT selectT
    cases r : a.earlier b
    · rw [← Bool.not_eq_true,Time.lt_iff] at r
      rw [Nat.min_eq_right (Nat.le_of_not_lt r)]
      rfl
    · rw [Nat.min_eq_left (Nat.le_of_lt ((Time.lt_iff _ _).mp r))]
      rfl
  rw [deadline,m,ok,Nat.lt_min] at p
  exact p
end VSIM
