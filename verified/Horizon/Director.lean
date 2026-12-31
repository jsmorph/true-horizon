module
public import Std
@[expose] public section
namespace Horizon

def boundWord (lo hi x : UInt64) : UInt64 :=
  if x < lo then lo else if hi < x then hi else x

theorem bound_spec (a b x : UInt64) (ok : a.toNat ≤ b.toNat) :
    (boundWord a b x).toNat = min b.toNat (max a.toNat x.toNat) := by
  unfold boundWord
  split <;> try split
  all_goals simp_all [UInt64.lt_iff_toNat_lt] <;> omega

-- Desired and measured track in tenths of a degree. Cross-track in
-- centi-NM biased by 1000. The result uses a 3600 bias.
def navTurn (desired track cross : UInt64) : UInt64 :=
  have angle := desired + 11400 - track - boundWord 5550 6450 (6*cross)
  if angle > 7200 then angle-5400 else if angle < 3600 then angle+1800 else angle-1800

def Turn (d t x y : Nat) : Prop :=
  let intercept : Int := max (-450) (min 450 (6*((x:Int)-1000)))
  let raw := (d:Int) - t - intercept
  let error := (y:Int)-3600
  (-1800 ≤ error) ∧ error ≤ 1800 ∧
    (error = raw ∨ error = raw-3600 ∨ error = raw+3600) ∧
    (-1800 ≤ raw → raw ≤ 1800 → error = raw)

theorem nav_spec (d t x : UInt64) (hd : d.toNat < 3600) (ht : t.toNat < 3600)
    (hx : x.toNat ≤ 2000) : Turn d.toNat t.toNat x.toNat (navTurn d t x).toNat := by
  let i := boundWord 5550 6450 (6*x)
  let w := d + 11400 - t - i
  have hi : i.toNat = min 6450 (max 5550 (6*x.toNat)) := by
    unfold i; rw [bound_spec _ _ _ (by decide)]; simp [UInt64.toNat_mul]; rw [Nat.mod_eq_of_lt (by omega)]
  have h : (d+11400).toNat = d.toNat + 11400 := by simp [UInt64.toNat_add]; omega
  have le : t ≤ d+11400 := by rw [UInt64.le_iff_toNat_le]; omega
  have h' := UInt64.toNat_sub_of_le _ _ le
  have li : i ≤ d+11400-t := by rw [UInt64.le_iff_toNat_le]; omega
  have hw : w.toNat = (d+11400-t).toNat - i.toNat := UInt64.toNat_sub_of_le _ _ li
  have eq : (w.toNat : Int) = 5400 + ((d.toNat : Int) - t.toNat -
      max (-450) (min 450 (6*((x.toNat:Int)-1000)))) := by omega
  change Turn _ _ _ (if w > 7200 then w-5400 else if w < 3600 then w+1800 else w-1800).toNat
  unfold Turn
  split
  · rename_i g; rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at g; simp at g
    have lo : 5400 ≤ w := by rw [UInt64.le_iff_toNat_le]; simp; omega
    rw [UInt64.toNat_sub_of_le _ _ lo]; simp; omega
  · rename_i g; rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at g; simp at g
    split <;> rename_i k <;> rw [UInt64.lt_iff_toNat_lt] at k <;> simp at k
    · simp [UInt64.toNat_add]; omega
    · have lo : 1800 ≤ w := by rw [UInt64.le_iff_toNat_le]; simp; omega
      rw [UInt64.toNat_sub_of_le _ _ lo]; simp; omega

-- Keep the initial turn direction near a reversal, then apply both
-- the bank limit and the 6 degree/second slew. One tick = 50 ms.
def bankStep (demand old cap ticks : UInt64) : UInt64 :=
  have dir := if demand < 1950 && old > 3620 then 5400
    else if demand > 5250 && old < 3580 then 1800 else demand
  have target := boundWord (3600-cap) (3600+cap) dir
  have step := if ticks > 10 then 30 else 3*ticks
  boundWord (old-step) (old+step) target

def BankModel (x o b t y : Nat) : Prop :=
  let request := if x < 1950 ∧ 3620 < o then 5400 else if 5250 < x ∧ o < 3580 then 1800 else x
  let target := min (3600+b) (max (3600-b) request)
  let step := 3 * min 10 t
  y ≤ o+step ∧ o ≤ y+step ∧ min target o ≤ y ∧ y ≤ max target o ∧
  (target ≤ o+step → o ≤ target+step → y = target) ∧
  (o+step < target → y = o+step) ∧ (target+step < o → y+step = o)

theorem bank_spec (x o b t : UInt64) (ho : 1800 ≤ o.toNat) (hh : o.toNat ≤ 5400)
    (hb : b.toNat ≤ 250) : BankModel x.toNat o.toNat b.toNat t.toNat (bankStep x o b t).toNat := by
  let step := if t > 10 then 30 else 3*t
  have hs : step.toNat = 3 * min 10 t.toNat := by
    unfold step; split <;> rename_i k <;> rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at k <;>
      simp at k <;> simp [UInt64.toNat_mul] <;> omega
  have c : b ≤ 3600 := by rw [UInt64.le_iff_toNat_le]; simp; omega
  have s : step ≤ o := by rw [UInt64.le_iff_toNat_le]; omega
  have lo := UInt64.toNat_sub_of_le _ _ c
  have lower := UInt64.toNat_sub_of_le _ _ s
  have hi : (3600+b).toNat = 3600 + b.toNat := by simp [UInt64.toNat_add]; omega
  have upper : (o+step).toNat = o.toNat + step.toNat := by rw [UInt64.toNat_add]; omega
  simp at lo
  unfold bankStep
  rw [bound_spec _ _ _ (show (o-step).toNat ≤ (o+step).toNat by omega),
    bound_spec _ _ _ (by omega), hi, lo, upper, lower, hs]
  simp only [BankModel, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt,
    UInt64.reduceToNat, apply_ite UInt64.toNat]
  split <;> try split
  all_goals omega

-- Vertical modes. Rate magnitudes are in ft/min, errors in ft.
-- For level change the supplied rate is the part of the actual climb
-- or descent toward the target. For VS it is the selected magnitude.
def captureAlt (flc remaining rate : UInt64) : UInt64 :=
  if remaining*5 ≤ rate || (flc = 1 && remaining ≤ 40) then 1 else 0

theorem capture_spec (f d r : UInt64) (hd : d.toNat ≤ 100000) :
    captureAlt f d r = 1 ↔ d.toNat*5 ≤ (if f = 1 then max 200 r.toNat else r.toNat) := by
  have e : (d*5).toNat = d.toNat * 5 := by simp [UInt64.toNat_mul]; omega
  by_cases flc : f = 1 <;> simp [captureAlt, flc, UInt64.le_iff_toNat_le, e] <;> omega

def altitudeRate (remaining cap : UInt64) : UInt64 :=
  if remaining*5 > cap then cap else remaining*5

theorem altitude_rate_spec (d c : UInt64) (hd : d.toNat ≤ 100000) :
    (altitudeRate d c).toNat = min (d.toNat*5) c.toNat := by
  have e : (d*5).toNat = d.toNat * 5 := by simp [UInt64.toNat_mul]; omega
  unfold altitudeRate
  split <;> rename_i h <;> rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at h <;> omega

-- Hold path height error = aircraft minus reference, biased by 5000.
-- Output = signed rate in half ft/min biased by 10000.
def vsRate (up rate above : UInt64) : UInt64 :=
  have base := if up = 1 then 25000 + 2*rate else 25000 - 2*rate
  base - boundWord 14400 15600 (above*3)

def VsModel (up : UInt64) (rate above y : Nat) : Prop :=
  let correction : Int := min 600 (max (-600) (3*((above:Int)-5000)))
  (y:Int)-10000 = (if up = 1 then 2*(rate:Int) else -2*(rate:Int)) - correction

theorem vs_spec (up r a : UInt64) (hr : r.toNat ≤ 2000) (ha : a.toNat ≤ 10000) :
    VsModel up r.toNat a.toNat (vsRate up r a).toNat := by
  let adjust := boundWord 14400 15600 (a*3)
  have he : adjust.toNat = min 15600 (max 14400 (a.toNat*3)) := by
    unfold adjust; rw [bound_spec _ _ _ (by decide)]; simp [UInt64.toNat_mul]; rw [Nat.mod_eq_of_lt (by omega)]
  have twice : (2*r).toNat = 2*r.toNat := by simp [UInt64.toNat_mul]; omega
  by_cases climb : up = 1
  · have base : (25000+2*r).toNat = 25000+2*r.toNat := by rw [UInt64.toNat_add,twice]; simp; omega
    have le : adjust ≤ 25000+2*r := by rw [UInt64.le_iff_toNat_le]; omega
    simp only [VsModel, vsRate, climb, ite_true]
    rw [UInt64.toNat_sub_of_le _ _ le]
    omega
  · have le : 2*r ≤ 25000 := by rw [UInt64.le_iff_toNat_le]; simp; omega
    have base := UInt64.toNat_sub_of_le _ _ le
    rw [twice] at base; simp at base
    have lo : adjust ≤ 25000-2*r := by rw [UInt64.le_iff_toNat_le]; omega
    simp only [VsModel, vsRate, climb, ite_false]
    rw [UInt64.toNat_sub_of_le _ _ lo]
    omega

-- Nominal path rate and path minus actual height both use a +5000 bias.
def pathRate (nominal below : UInt64) : UInt64 :=
  boundWord 3000 5500 (nominal + boundWord 19400 20600 (below*4) - 20000)

def PathRateModel (n b y : Nat) : Prop :=
  let add : Int := min 600 (max (-600) (4*((b:Int)-5000)))
  (y:Int)-5000 = min 500 (max (-2000) (((n:Int)-5000)+add))

set_option maxRecDepth 8000 in
theorem path_rate_spec (n b : UInt64) (hn : 600 ≤ n.toNat) (hn' : n.toNat ≤ 10000)
    (hb : b.toNat ≤ 10000) : PathRateModel n.toNat b.toNat (pathRate n b).toNat := by
  let corr := boundWord 19400 20600 (b*4)
  have he : corr.toNat = min 20600 (max 19400 (b.toNat*4)) := by
    unfold corr; rw [bound_spec _ _ _ (by decide)]; simp [UInt64.toNat_mul]; rw [Nat.mod_eq_of_lt (by omega)]
  have add : (n+corr).toNat = n.toNat+corr.toNat := by rw [UInt64.toNat_add]; omega
  have lo : 20000 ≤ n+corr := by rw [UInt64.le_iff_toNat_le]; simp; omega
  unfold PathRateModel pathRate
  rw [bound_spec _ _ _ (by decide), UInt64.toNat_sub_of_le _ _ lo]
  simp only [UInt64.reduceToNat]
  omega

end Horizon
