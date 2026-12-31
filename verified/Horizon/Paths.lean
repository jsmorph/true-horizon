module
public import Std
@[expose] public section
namespace Horizon

-- Centi-NM, nonnegative feet above threshold (negative heights clamp to zero),
-- and tenths of degrees off course. Unknown threshold is represented explicitly.
def phase (depart known dist height offAngle held inbound : UInt64) : UInt64 :=
  if depart = 1 then 2 else if known = 1 then
    if held = 1 then
      if dist ≤ 520 && height ≤ 1000 && (dist ≤ 100 || inbound = 1 || offAngle < 1000)
      then 1 else 0
    else if dist ≤ 500 && height ≤ 900 && (inbound = 1 || offAngle < 900)
      then 1 else 0
  else 0

theorem phase_spec (d k x h a old i : UInt64) :
    let p := phase d k x h a old i
    (p = 2 ↔ d = 1) ∧
    (p = 1 ↔ d ≠ 1 ∧ k = 1 ∧
      x.toNat ≤ (if old = 1 then 520 else 500) ∧
      h.toNat ≤ (if old = 1 then 1000 else 900) ∧
      ((old = 1 ∧ x.toNat ≤ 100) ∨ i = 1 ∨ a.toNat < (if old = 1 then 1000 else 900))) ∧
    (p = 0 ∨ p = 1 ∨ p = 2) := by
  simp [phase, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  grind

-- Positive sink magnitude, ft/min. Returns descent state, caution height (ft)
-- and reaction delay including the panel lag (s).
def margins (p sink held : UInt64) : UInt64 × UInt64 × UInt64 :=
  have limit : UInt64 := if held = 1 then 200 else 300
  have down : UInt64 := if sink > limit then 1 else 0
  have feet : UInt64 := if p = 2 then 100 else if p = 1 then
                if down = 1 then 100 else 150
              else if down = 1 then 200 else 250
  (down, feet, if p = 1 || p = 2 then 2 else 4)

theorem margins_spec (p sink old : UInt64) :
    let m := margins p sink old
    (m.1 = 1 ↔ sink.toNat > 300 ∨ (old = 1 ∧ sink.toNat > 200)) ∧
    ((p = 2 ∧ m.2 = (100,2)) ∨
     (p = 1 ∧ m.2 = (if m.1 = 1 then 100 else 150,2)) ∨
     (p ≠ 2 ∧ p ≠ 1 ∧ m.2 = (if m.1 = 1 then 200 else 250,4))) := by
  simp [margins, UInt64.lt_iff_toNat_lt, gt_iff_lt, apply_ite UInt64.toNat]
  grind

/-- Quarter-g recovery. v in cm/s, delay in ms. The two rational areas are
    rounded upward separately. 2a = 196133/400 cm/s² for g = 9.80665 m/s². -/
def loss (v delay : UInt64) : UInt64 :=
  (v * delay + 999) / 1000 + (400 * v * v + 196132) / 196133

theorem loss_spec (v d : UInt64) (hv : v.toNat ≤ 10000) (hd : d.toNat ≤ 60000) :
    let area := v.toNat * d.toNat * 196133 + 400 * v.toNat * v.toNat * 1000
    let estimate := (loss v d).toNat * 196133000
    area ≤ estimate ∧ estimate < area + 392266000 := by
  have ha : v.toNat * d.toNat ≤ 600000000 := Nat.mul_le_mul hv hd
  have hb : 400 * v.toNat ≤ 4000000 := Nat.mul_le_mul_left 400 hv
  have hc : 400 * v.toNat * v.toNat ≤ 40000000000 := Nat.mul_le_mul hb hv
  simp only [loss, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_mul, UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (show 400 * v.toNat < 2 ^ 64 by omega)]
  omega

-- Remaining altitude in feet.  Loss per nautical mile is supplied by a
-- wind/airspeed model as a nonnegative integer upper bound in ft/NM.
-- Return (meets reserve, magnitude) rather than a wrapped subtraction.
def glideBudget (available turn speed distance rate reserve : UInt64) : UInt64 × UInt64 :=
  let cost := turn + speed + (distance * rate + 99) / 100 + reserve
  if cost ≤ available then (1, available - cost) else (0, cost - available)

theorem glideBudget_spec (a t s d r h : UInt64)
    (ht : t.toNat ≤ 1000000) (hs : s.toNat ≤ 1000000)
    (hd : d.toNat ≤ 1000000) (hr : r.toNat ≤ 1000000) (hh : h.toNat ≤ 1000000) :
    let z := glideBudget a t s d r h
    let cost := (t.toNat+s.toNat+h.toNat)*100 + d.toNat*r.toNat
    (z.1 = 1 ↔ cost ≤ a.toNat * 100) ∧
    (z.1 = 1 → z.2.toNat * 100 + cost ≤ a.toNat * 100 ∧
      a.toNat * 100 < (z.2.toNat + 1)*100 + cost) ∧
    (z.1 = 0 → a.toNat * 100 + z.2.toNat * 100 ≥ cost ∧
      a.toNat * 100 + z.2.toNat * 100 < cost + 100) := by
  have hb : d.toNat*r.toNat ≤ 1000000000000 := Nat.mul_le_mul hd hr
  let k := t + s + (d * r + 99) / 100 + h
  have hk : k.toNat = t.toNat+s.toNat+(d.toNat*r.toNat+99)/100+h.toNat := by
    simp only [k, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.reduceToNat]
    omega
  by_cases H : k ≤ a
  · simp only [glideBudget, show t + s + (d * r + 99) / 100 + h = k from rfl,
      H, ite_true, UInt64.toNat_sub_of_le a k H]
    rw [UInt64.le_iff_toNat_le] at H
    simp <;> omega
  · have l : a ≤ k := by rw [UInt64.le_iff_toNat_le] at H ⊢; omega
    simp only [glideBudget, show t + s + (d * r + 99) / 100 + h = k from rfl,
      H, ite_false, UInt64.toNat_sub_of_le k a l]
    rw [UInt64.le_iff_toNat_le] at H
    simp <;> omega

-- 0 unknown coverage, 1 clear, 2 conflict. Positive evidence of a conflict
-- survives a later gap. All heights use the same datum and fixed scale.
def corridor (prior known lower upper required : UInt64) : UInt64 :=
  if prior = 2 then 2 else if known = 1 then
    if lower < upper then 2 else if lower - upper < required then 2
    else if prior = 1 then 1 else 0
  else 0

theorem corridor_spec (s k a b c : UInt64) :
    (corridor s k a b c = 1 ↔ s = 1 ∧ k = 1 ∧ b.toNat + c.toNat ≤ a.toNat) ∧
    (corridor s k a b c = 2 ↔ s = 2 ∨ (k = 1 ∧ a.toNat < b.toNat + c.toNat)) := by
  by_cases h : b ≤ a
  · have hh := UInt64.toNat_sub_of_le a b h
    rw [UInt64.le_iff_toNat_le] at h
    simp [corridor, UInt64.lt_iff_toNat_lt, hh, Nat.not_lt_of_le h]
    grind
  · rw [UInt64.le_iff_toNat_le] at h
    simp [corridor, UInt64.lt_iff_toNat_lt, Nat.lt_of_not_ge h]
    grind

structure Sample where
  known : UInt64
  lower : UInt64
  upper : UInt64
  required : UInt64

def clearance (s : UInt64) (xs : List Sample) : UInt64 :=
  xs.foldl (fun acc x => corridor acc x.known x.lower x.upper x.required) s

theorem clearance_iff (xs : List Sample) (s : UInt64) :
    clearance s xs = 1 ↔ s = 1 ∧ ∀ x ∈ xs,
      x.known = 1 ∧ x.upper.toNat + x.required.toNat ≤ x.lower.toNat := by
  induction xs generalizing s with
  | nil => simp [clearance]
  | cons x xs ih =>
    change clearance (corridor s x.known x.lower x.upper x.required) xs = 1 ↔ _
    rw [ih, (corridor_spec ..).1]
    simp [and_assoc]

end Horizon
