module
public import Horizon.Attitude
@[expose] public section
namespace Horizon

-- The input integral and the running signed error are mathematical witnesses,
-- not additional arguments trusted from the producer at run time.
structure Slice where
  speed : UInt64
  duration : UInt64
  uncertainty : UInt64
  negative : Bool
  integral : Int

def Slice.sound (s : Slice) : Prop :=
  let amount := ((s.speed.toNat * s.duration.toNat : Nat) : Int)
  let width := ((s.uncertainty.toNat * s.duration.toNat : Nat) : Int)
  let diff := (if s.negative then -amount else amount) - s.integral
  s.speed.toNat ≤ 1000000 ∧ s.duration.toNat ≤ 1000000 ∧
    s.uncertainty.toNat ≤ 1000000 ∧ -width ≤ diff ∧ diff ≤ width

def Slice.radius (s : Slice) := s.uncertainty.toNat * s.duration.toNat + 500

def projectStep (acc : Int × UInt64) (s : Slice) : Int × UInt64 :=
  let z := project s.speed s.duration s.uncertainty acc.2
  let step := ((z.1.toNat * 1000 : Nat) : Int)
  (acc.1 + (if s.negative then -step else step) - s.integral, z.2)

-- At any length the reported radius is exactly the sum of the prior error
-- budget and every sample's rate error and half-unit rounding allowance.
theorem trace_error (xs : List Slice) (initial : Int) (budget : UInt64)
    (start : -(budget.toNat : Int) ≤ initial ∧ initial ≤ (budget.toNat : Int))
    (samples : ∀ x ∈ xs, x.sound)
    (fits : budget.toNat + (xs.map Slice.radius).sum ≤ 1000000000000000) :
    let z := xs.foldl projectStep (initial,budget)
    z.2.toNat = budget.toNat + (xs.map Slice.radius).sum ∧
    -(z.2.toNat : Int) ≤ z.1 ∧ z.1 ≤ (z.2.toNat : Int) := by
  induction xs generalizing initial budget with
  | nil => simpa
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at fits ⊢
    obtain ⟨v,t,e,interval⟩ := samples x List.mem_cons_self
    have b : budget.toNat ≤ 1000000000000000 := by omega
    let next := projectStep (initial,budget) x
    have rad : next.2.toNat = budget.toNat + x.radius := by
      have h := (projection_spec _ _ _ _ v t e b).2.2
      exact h.trans (Nat.add_assoc ..)
    have enclosure : -(next.2.toNat : Int) ≤ next.1 ∧ next.1 ≤ (next.2.toNat : Int) :=
      accumulated_error _ _ _ _ v t e b x.negative initial x.integral start interval
    have tail := ih next.1 next.2 enclosure
      (fun y hy => samples y (List.mem_cons_of_mem x hy)) (by omega)
    exact ⟨tail.1.trans (by rw [rad,Nat.add_assoc]), tail.2⟩

end Horizon
