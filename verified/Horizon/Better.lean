module
public import Std
@[expose] public section
namespace Horizon

-- id is the current qualifying alternative, or zero if none. A report is
-- either a new Better notice (1), or inclusion in OutOfReach (2).
def betterDwell (pending age dt id seen short : UInt64) : UInt64 × UInt64 × UInt64 :=
  if id = 0 || seen = 1 then (0,0,0)
  else if short = 1 then (0,0,2)
  else if id ≠ pending then (id,0,0)
  else if age + dt ≥ 5000 then (0,0,1)
  else (id,age+dt,0)

def DwellRule (pending age dt id seen short : UInt64) (out : UInt64 × UInt64 × UInt64) : Prop :=
  let available := id ≠ 0 ∧ seen ≠ 1
  (out.2.2 = 1 ↔ available ∧ short ≠ 1 ∧ id = pending ∧ 5000 ≤ age.toNat + dt.toNat) ∧
  (out.2.2 = 2 ↔ available ∧ short = 1) ∧
  (¬available → out = (0,0,0)) ∧
  (available → short ≠ 1 → id ≠ pending → out = (id,0,0)) ∧
  (available → short ≠ 1 → id = pending → age.toNat + dt.toNat < 5000 →
    out.1 = id ∧ out.2.1.toNat = age.toNat + dt.toNat ∧ out.2.2 = 0) ∧
  out.2.1.toNat < 5000 ∧ (out.2.2 ≠ 0 → out.1 = 0 ∧ out.2.1 = 0)

theorem better_spec (p a d i s h : UInt64) (ha : a.toNat < 5000) (hd : d.toNat < 2^32) :
    DwellRule p a d i s h (betterDwell p a d i s h) := by
  have sum : (a+d).toNat = a.toNat + d.toNat := by rw [UInt64.toNat_add]; omega
  simp only [DwellRule, betterDwell, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le,
    UInt64.le_iff_toNat_le, sum, UInt64.reduceToNat]
  split <;> simp_all <;> grind

-- Model the per-declaration set maintained by the panel. A report inserts
-- the candidate exactly once, even if intervening reports name other fields.
def remember (announced : List UInt64) (p a d i h : UInt64) : List UInt64 :=
  let y := betterDwell p a d i (if i ∈ announced then 1 else 0) h
  if y.2.2 = 0 then announced else i :: announced

theorem remember_once (xs : List UInt64) (p a d i h : UInt64) (unique : xs.Nodup) :
    (remember xs p a d i h).Nodup ∧ ∀ j ∈ xs, j ∈ remember xs p a d i h := by
  by_cases hi : i ∈ xs
  · simp [remember, hi, betterDwell, unique]
  · unfold remember
    split <;> simp [unique, hi] <;> grind

end Horizon
