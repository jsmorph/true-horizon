module
public import Std
@[expose] public section

namespace Horizon

-- Each clock is a monotonic count in milliseconds since a reset.  An intervening
-- bad sample resets the timer.  The producer validates pressure and age.
def altitude (pod cabin prior seen since now : UInt64) : UInt64 × UInt64 × UInt64 :=
  if pod = 1 then
    let start := if seen = 1 && since ≤ now then since else now
    let src := if prior = 1 then 1 else if cabin = 1 then
                 if now - start < 2000 then 2 else 1
               else 1
    (src, 1, start)
  else (if cabin = 1 then 2 else 0, 0, 0)

def StaticDue (p c old seen start now : UInt64) : Prop :=
  p = 1 ∧ (old = 1 ∨ c ≠ 1 ∨ (seen = 1 ∧ start.toNat + 2000 ≤ now.toNat))

theorem altitude_spec (p c old seen start now : UInt64) :
    let out := altitude p c old seen start now
    (out.1 = 1 ↔ StaticDue p c old seen start now) ∧
    (out.1 = 2 ↔ c = 1 ∧ ¬ StaticDue p c old seen start now) ∧
    (out.1 = 0 ↔ p ≠ 1 ∧ c ≠ 1) ∧
    (out.2.1 = 1 ↔ p = 1) ∧
    out.2.2 = (if p ≠ 1 then 0 else if seen = 1 ∧ start ≤ now then start else now) := by
  have due : ∀ t : UInt64, t ≤ now → (now - t < 2000 ↔ ¬ t.toNat + 2000 ≤ now.toNat) := by
    intro t h
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le now t h]
    simp
    omega
  by_cases h : start ≤ now
  · simp [altitude, StaticDue, h]
    grind
  · have late : ¬ start.toNat + 2000 ≤ now.toNat := by
      rw [UInt64.le_iff_toNat_le] at h
      omega
    simp [altitude, StaticDue, h, late]
    grind

/-- Clearance in sixteenths of a foot with a 65536 ft offset. Zero means missing.
    0 none, 1 straight, 2 left, 3 right. A straight fallback has no clearance guarantee. -/
def escape (climb left right heading glide : UInt64) : UInt64 :=
  let straight := if glide = 1 then 0 else 1
  let room := if left > right then left else right
  let turn := if left > right then 2 else 3
  if climb ≥ 1050976 then straight
  else if heading = 1 then
    if climb = 0 then
      if glide = 1 then 0 else if room > 0 then turn else straight
    else
      let need := if glide = 1 then 4800 else if room ≥ 1050976 then 0 else 2400
      if room > climb + need then turn else straight
  else straight

def TurnAllowed (c l r h g : UInt64) : Prop :=
  let room := max l.toNat r.toNat
  h = 1 ∧ c.toNat < 1050976 ∧
    ((c = 0 ∧ g ≠ 1 ∧ room > 0) ∨
      (c ≠ 0 ∧ room > c.toNat + (if g = 1 then 4800 else if room ≥ 1050976 then 0 else 2400)))

theorem escape_spec (c l r h g : UInt64) :
    let v := escape c l r h g
    (v = 2 ∨ v = 3 ↔ TurnAllowed c l r h g) ∧
    (v = 2 → l > r) ∧ (v = 3 → r ≥ l) ∧
    (v = 1 ↔ g ≠ 1 ∧ ¬ TurnAllowed c l r h g) ∧
    (v = 0 ↔ g = 1 ∧ ¬ TurnAllowed c l r h g) := by
  have add (x : UInt64) (hx : x.toNat ≤ 4800) (hc : c.toNat < 1050976) :
      (c+x).toNat = c.toNat+x.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  by_cases hc : c.toNat < 1050976
  · have a := add 4800 (by decide) hc
    have b := add 2400 (by decide) hc
    simp only [escape, TurnAllowed, ge_iff_le, gt_iff_lt, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
    simp [Nat.not_le_of_lt hc] at a b ⊢
    grind
  · simp [escape, TurnAllowed, UInt64.le_iff_toNat_le, hc, Nat.le_of_not_gt hc]
    grind

-- Speed inputs in tenths of a knot. Ratio in hundredths. Heights in whole feet.
def profile (vs1 vno vne vg ratio up down arrive land vref vs0 vfe vr vy : UInt64) : UInt64 :=
  if 250 ≤ vs1 && vs1 < vno && vno < vne && vne ≤ 4000 &&
    vs1 ≤ vg && vg ≤ vno && 400 ≤ ratio && ratio ≤ 6000 &&
    vs1 + 50 ≤ up && up ≤ vno && vs1 + 50 ≤ down && down ≤ vno &&
    arrive ≤ 3000 && 300 ≤ land && land ≤ 10000 &&
    250 ≤ vs0 && vs0 ≤ vs1 && vs0 < vfe && vfe ≤ vno &&
    vs0 ≤ vref && vref ≤ vno && vs0 ≤ vr && vr ≤ vno && vs0 ≤ vy && vy ≤ vno
  then 1 else 0

def Within (n lo hi : Nat) : Prop := lo ≤ n ∧ n ≤ hi

theorem profile_spec (a b c d e f g h i j k l m n : UInt64) :
    profile a b c d e f g h i j k l m n = 1 ↔
    Within a.toNat 250 b.toNat ∧ a < b ∧ b < c ∧ c.toNat ≤ 4000 ∧
    Within d.toNat a.toNat b.toNat ∧ Within e.toNat 400 6000 ∧
    Within f.toNat (a.toNat+50) b.toNat ∧ Within g.toNat (a.toNat+50) b.toNat ∧
    h.toNat ≤ 3000 ∧ Within i.toNat 300 10000 ∧ Within k.toNat 250 a.toNat ∧
    k < l ∧ l ≤ b ∧ Within j.toNat k.toNat b.toNat ∧
    Within m.toNat k.toNat b.toNat ∧ Within n.toNat k.toNat b.toNat := by
  have hadd : a.toNat ≤ 4000 → (a+50).toNat = a.toNat + 50 := by
    intro ha
    simp [UInt64.toNat_add]
    omega
  simp [profile, Within, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  grind

-- Exact interpolation between bracketing rows. roundUp=1 for required landing
-- distance, 0 for achievable climb. Inputs bounded as in interpolation_spec.
def interpolate (y z t span roundUp : UInt64) : UInt64 :=
  if span = 0 then 0 else if span < t then 0 else
    let extra := if roundUp = 1 then span - 1 else 0
    ((span - t) * y + t * z + extra) / span

theorem interpolation_spec (y z t w u : UInt64) (ty : y.toNat ≤ 1000000)
    (tz : z.toNat ≤ 1000000) (tw : w.toNat ≤ 1000000) (lo : 1 ≤ w.toNat)
    (hi : t.toNat ≤ w.toNat) :
    (interpolate y z t w u).toNat =
    ((w.toNat - t.toNat) * y.toNat + t.toNat * z.toNat +
      (if u = 1 then w.toNat - 1 else 0)) / w.toNat := by
  have prod (a b : Nat) (ha : a ≤ 1000000) (hb : b ≤ 1000000) :
      a*b ≤ 1000000000000 := Nat.mul_le_mul ha hb
  have ha := prod (w.toNat - t.toNat) y.toNat (by omega) ty
  have hb := prod t.toNat z.toNat (by omega) tz
  have wh : w ≠ 0 := by intro hw; subst w; simp at lo
  have wt : ¬ w < t := by rw [UInt64.lt_iff_toNat_lt]; omega
  have one : (1 : UInt64) ≤ w := by rw [UInt64.le_iff_toNat_le]; exact lo
  simp only [interpolate, wh, wt, ite_false, UInt64.toNat_div, UInt64.toNat_add,
    UInt64.toNat_mul, UInt64.toNat_sub_of_le w t (UInt64.le_iff_toNat_le.mpr hi),
    apply_ite UInt64.toNat, UInt64.toNat_sub_of_le w 1 one, UInt64.reduceToNat]
  congr 1
  split <;> omega


-- The host brackets a known pressure altitude between neighboring rows.
-- Returns (available, value). Landing cannot extrapolate above the table.
def table (known atFt low high y z landing : UInt64) : UInt64 × UInt64 :=
  if known = 1 && low < high then
    if atFt ≤ low then (1,y)
    else if high < atFt then (if landing = 1 then (0,0) else (1,z))
    else (1,interpolate y z (atFt-low) (high-low) landing)
  else (0,0)

theorem table_spec (k x a b y z l : UInt64) :
    let t := table k x a b y z l
    (t.1 = 1 ↔ k = 1 ∧ a < b ∧ (l ≠ 1 ∨ x ≤ b)) ∧
    (t.1 = 1 → x ≤ a → t.2 = y) ∧ (t.1 = 1 → b < x → t.2 = z) ∧
    (k = 1 → a < x → x ≤ b → t.2 = interpolate y z (x-a) (b-a) l) := by
  simp [table, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  grind

-- Given upper bounds on obstacle distance and ground roll, scale by the
-- selected sea-level distance and apply the unpaved penalty in permille.
-- Unknown or insufficient runway never qualifies.
def runway (valid lengthHundreds setting paved over roll penalty sea : UInt64) : UInt64 :=
  let grass := if paved = 1 then 0 else penalty * roll
  if valid = 1 && lengthHundreds > 0 && sea > 0 &&
      setting * (over * 1000 + grass) ≤ lengthHundreds * 100000 * sea
  then 1 else 0

set_option maxRecDepth 4096 in
theorem runway_spec (k n s p o g f a : UInt64)
    (hn : n.toNat ≤ 1000) (hs : s.toNat ≤ 10000) (ho : o.toNat ≤ 100000)
    (hg : g.toNat ≤ 100000) (hf : f.toNat ≤ 2000) (ha : a.toNat ≤ 100000) :
    runway k n s p o g f a = 1 ↔
    k = 1 ∧ n.toNat > 0 ∧ a.toNat > 0 ∧
    s.toNat * (o.toNat*1000 + (if p = 1 then 0 else f.toNat*g.toNat)) ≤
      n.toNat * 100000 * a.toNat := by
  have gg : f.toNat*g.toNat ≤ 200000000 := Nat.mul_le_mul hf hg
  have nn : n.toNat*100000 ≤ 100000000 := by omega
  have rhs : n.toNat*100000*a.toNat ≤ 10000000000000 := Nat.mul_le_mul nn ha
  have bg : o.toNat*1000 + (if p = 1 then 0 else f.toNat*g.toNat) ≤ 300000000 := by
    split <;> omega
  have lhs : s.toNat * (o.toNat*1000 + (if p = 1 then 0 else f.toNat*g.toNat)) ≤
      3000000000000 := Nat.mul_le_mul hs bg
  have costEq : (o * 1000 + (if p = 1 then 0 else f*g)).toNat =
      o.toNat*1000 + (if p = 1 then 0 else f.toNat*g.toNat) := by
    simp only [UInt64.toNat_add, apply_ite UInt64.toNat, UInt64.toNat_mul, UInt64.reduceToNat]
    split <;> omega
  simp only [runway, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, UInt64.toNat_mul, UInt64.reduceToNat, costEq]
  rw [Nat.mod_eq_of_lt (show n.toNat*100000 < 2^64 by omega)]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt lhs (show 3000000000000 < 2^64 by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt rhs (show 10000000000000 < 2^64 by decide))]
  simp

end Horizon
