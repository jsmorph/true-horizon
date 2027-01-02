import vsim.integrity.proof.Spec
open P4 GlideRV
namespace VSIM.Integrity
set_option maxHeartbeats 3000000

-- The natural-time specification has no modular arithmetic.
theorem past_iff (a b : Time) (limit : W) :
    past a b limit = true ↔ a.us + limit.toNat < b.us := by
  have top (u : Time) : u.us < 18446744073709551616 := by
    have := UInt32.toNat_lt u.hi
    have := UInt32.toNat_lt u.lo
    unfold Time.us
    omega
  have := UInt32.toNat_lt limit
  have := top a
  have := top b
  rw [past,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Time.lt_iff,Time.lt_iff,
      Time.plus_exact]
  omega

def Span (a b : Time) := a.us < b.us ∧ b.us ≤ a.us + 1000000

theorem span_iff (a b : Time) : valid a b = true ↔ Span a b := by
  rw [valid,Bool.and_eq_true,Time.lt_iff,Bool.not_eq_true',← Bool.not_eq_true,
      past_iff,Nat.not_lt]
  rfl

-- Low-word subtraction suffices after the independent full-width span check.
theorem elapsed (a b : Time) (h : Span a b) :
    (b.lo-a.lo).toNat = b.us - a.us := by
  have := UInt32.toNat_lt a.lo
  have := UInt32.toNat_lt b.lo
  unfold Span Time.us at *
  rw [UInt32.toNat_sub]
  omega

def drift (a b : Nat) := decide (a + 200 < b) || decide (b + 200 < a)
def duration (x : Words) (i : Nat) :=
  (current x i).us - (previous x i).us

theorem delta_exact {x i} (h : bounded x i = true) :
    (delta x i).toNat = duration x i ∧ (delta x i + 200).toNat = duration x i + 200 := by
  have p := (span_iff _ _).mp h
  have eq : (delta x i).toNat = duration x i := elapsed _ _ p
  refine ⟨eq,?_⟩
  rw [UInt32.toNat_add,eq]
  simp only [UInt32.reduceToNat,duration]
  unfold Span at p
  omega

theorem skew_exact {x i j} (h : bounded x i = true) (k : bounded x j = true) :
    skew x i j = (seen x && !interval x && drift (duration x i) (duration x j)) := by
  obtain ⟨a,b⟩ := delta_exact h
  obtain ⟨c,d⟩ := delta_exact k
  simp only [skew,drift,UInt32.lt_iff_toNat_lt,a,b,c,d]

def clockFault (x : Words) :=
  interval x || skew x 0 1 || skew x 0 2 || skew x 1 2

def Timely (x : Words) :=
  seen x = true →
    Span (previous x 0) (current x 0) ∧ Span (previous x 1) (current x 1) ∧
    Span (previous x 2) (current x 2) ∧
    drift (duration x 0) (duration x 1) = false ∧
    drift (duration x 0) (duration x 2) = false ∧
    drift (duration x 1) (duration x 2) = false

theorem clock_exact (x : Words) : clockFault x = false ↔ Timely x := by
  cases s : seen x
  · simp [clockFault,skew,interval,Timely,s]
  by_cases all : bounded x 0 = true ∧ bounded x 1 = true ∧ bounded x 2 = true
  · obtain ⟨a,b,c⟩ := all
    rw [clockFault,skew_exact a b,skew_exact a c,skew_exact b c]
    simp [interval,Timely,s,a,b,c,(span_iff _ _).mp a,(span_iff _ _).mp b,
          (span_iff _ _).mp c,and_assoc]
  · have bad : interval x = true := by simp [interval,s]; grind
    simp only [bounded,span_iff] at all
    simp [clockFault,bad,Timely,s]
    grind

theorem usable (x : Words) :
    ok x = true ↔ x 3 = 0 ∧ headerBad x = false ∧ malformed x = false ∧
      x 23 = 1 ∧ Timely x := by
  rw [← clock_exact]
  simp [ok,lock,clockFault,missing,and_assoc]

theorem difference (a b : Nat) :
    drift a b = false ↔ a ≤ b+200 ∧ b ≤ a+200 := by
  simp [drift,and_comm]
end VSIM.Integrity
