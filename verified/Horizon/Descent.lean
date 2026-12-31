module
public import Std
@[expose] public section
namespace Horizon

-- A straight segment within a longer route contributes only positive
-- along-track distance. Keep the signed word until this conversion.
def legLength (x : UInt64) : UInt64 :=
  if x ≤ 400000000000000 then 0 else (x-400000000000000)/1000000

theorem leg_length_spec (x : UInt64) :
    (legLength x).toNat = (x.toNat - 400000000000000) / 1000000 := by
  unfold legLength
  split
  · rename_i h
    simp only [UInt64.le_iff_toNat_le,UInt64.reduceToNat] at h
    rw [Nat.sub_eq_zero_of_le h]
    rfl
  · rename_i h
    rw [UInt64.toNat_div,UInt64.toNat_sub_of_le _ _ (by simp only [UInt64.le_iff_toNat_le] at h ⊢; omega)]
    rfl

-- Sum nonnegative leg remainders in micro-NM. Reserve 2000000001
-- for a missing leg or an excessive (>2000 NM) complete path.
def appendLeg (a b : UInt64) : UInt64 :=
  if a > 2000000000 || b > 2000000000 then 2000000001
  else if a+b > 2000000000 then 2000000001 else a+b

theorem append_leg_spec (a b : UInt64) :
    (appendLeg a b).toNat = min 2000000001 (a.toNat+b.toNat) := by
  simp only [appendLeg,gt_iff_lt,Bool.or_eq_true,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,
    UInt64.toNat_add,UInt64.reduceToNat]
  split
  · simp; omega
  · split <;> simp [UInt64.toNat_add] <;> omega

theorem path_sum_spec (ds : List UInt64) :
    (ds.foldr appendLeg 0).toNat = min 2000000001 (ds.map UInt64.toNat).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldr_cons,append_leg_spec,ih,List.map_cons,List.sum_cons]
    omega

-- The final offset is the signed projection toward the threshold from
-- the last fix, in trackLine units. A side displacement adds no length.
-- Distances and altitude are rounded only at the indicated boundaries.
def pathProfile (legs offset slope speed crossing : UInt64) : UInt64 × UInt64 × UInt64 :=
  if legs > 2000000000 then (0,0,0)
  else
    let d := legs+offset/1000000
    let above := if d < 400000000 then 0 else d-400000000
    let v := if speed < 40000 then 40000 else speed
    (d,crossing+(above*slope+500000000)/1000000000,(v*slope+30000000)/60000000)

def ProfileModel (legs offset slope speed crossing : Nat) (out : UInt64 × UInt64 × UInt64) : Prop :=
  let d := legs + offset/1000000
  let rise := (d-400000000)*slope
  let sink := max speed 40000 * slope
  (2000000000 < legs → out = (0,0,0)) ∧
  (legs ≤ 2000000000 →
    out.1.toNat = d ∧
    out.2.1.toNat = crossing+(rise+500000000)/1000000000 ∧
    out.2.2.toNat = (sink+30000000)/60000000 ∧
    (d ≤ 400000000 → out.2.1.toNat = crossing))

theorem path_profile_spec (l x a v c : UInt64) (hx : x.toNat ≤ 800000000000000)
    (ha : a.toNat ≤ 2000000000) (hv : v.toNat ≤ 1000000) (hc : c.toNat ≤ 200000000) :
    ProfileModel l.toNat x.toNat a.toNat v.toNat c.toNat (pathProfile l x a v c) := by
  simp only [pathProfile,gt_iff_lt,UInt64.lt_iff_toNat_lt,UInt64.reduceToNat]
  split
  · rename_i h; simp [ProfileModel, Nat.not_le_of_lt h]
  · rename_i h
    let d := l+x/1000000
    let pos := if d.toNat < 400000000 then (0 : UInt64) else d-400000000
    let vel := if v.toNat < 40000 then (40000 : UInt64) else v
    have hd : d.toNat = l.toNat+x.toNat/1000000 := by
      simp only [d,UInt64.toNat_add,UInt64.toNat_div,UInt64.reduceToNat]; omega
    have hp : pos.toNat = d.toNat-400000000 := by
      unfold pos
      split
      · simp; omega
      · have le : (400000000 : UInt64) ≤ d := by simp [UInt64.le_iff_toNat_le]; omega
        rw [UInt64.toNat_sub_of_le _ _ le]; rfl
    have he : vel.toNat = max v.toNat 40000 := by
      unfold vel
      split <;> (try simp only [UInt64.reduceToNat]) <;> omega
    have ba := Nat.mul_le_mul (show pos.toNat ≤ 2400000000 by omega) ha
    have bv := Nat.mul_le_mul (show vel.toNat ≤ 1000000 by omega) ha
    change ProfileModel _ _ _ _ _ (d,c+(pos*a+500000000)/1000000000,(vel*a+30000000)/60000000)
    simp only [ProfileModel,UInt64.toNat_add,UInt64.toNat_div,UInt64.toNat_mul,UInt64.reduceToNat,
      ← hd,← hp,← he]
    refine ⟨fun h' => False.elim (h h'),fun _ => ⟨trivial,?_,?_,?_⟩⟩
    · omega
    · omega
    · intro passed
      have zero : pos.toNat = 0 := by omega
      rw [zero,Nat.zero_mul]
      omega

-- Decision altitude is inclusive, minimum descent altitude adds 20 ft.
-- Biased feet with zero reserved for missing reports.
def atMinimum (a m decision : UInt64) : UInt64 :=
  if a != 0 && m != 0 && a ≤ m+(if decision = 1 then 0 else 20) then 1 else 0

theorem at_minimum_spec (a m d : UInt64) (hm : m.toNat ≤ 200000) :
    atMinimum a m d = 1 ↔ a ≠ 0 ∧ m ≠ 0 ∧
      a.toNat ≤ m.toNat+(if d = 1 then 0 else 20) := by
  by_cases h : d = 1 <;> simp [atMinimum,h,UInt64.le_iff_toNat_le,UInt64.toNat_add] <;> grind

-- With the same slope, moving one micro-NM closer cannot raise the
-- target. Even at 2000 ft/NM, rounding can lower it by at most 2 milli-ft.
theorem profile_continuity (d a : Nat) (ha : a ≤ 2000000000) :
    let x := (d*a+500000000)/1000000000
    let y := ((d+1)*a+500000000)/1000000000
    x ≤ y ∧ y ≤ x+2 := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

end Horizon
