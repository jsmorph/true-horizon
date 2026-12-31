module
public import Std
@[expose] public section
namespace Horizon

-- Stable rank in the eligible subset. Count eligible predecessors up to capacity.
def landField (flags runway : UInt64) : UInt64 :=
  if flags%4 == 3 || (flags/4)%4 == 3 || runway < 15 then 0 else 1

theorem land_spec (f r : UInt64) :
    landField f r = 1 ↔ f.toNat%4 ≠ 3 ∧ (f.toNat/4)%4 ≠ 3 ∧ 15 ≤ r.toNat := by
  simp [landField,UInt64.lt_iff_toNat_lt,← UInt64.toNat_inj,UInt64.toNat_mod,UInt64.toNat_div]
  grind

def countNear (n dist id other index usable : UInt64) : UInt64 :=
  if n < 12 && usable == 1 && (other < dist || (other == dist && index < id))
    then n+1 else n

structure Site where
  dist : UInt64
  id : UInt64
  usable : UInt64

def earlierSite (x y : Site) : Bool :=
  y.usable == 1 && (y.dist < x.dist || (y.dist == x.dist && y.id < x.id))

def countSite (x y : Site) (n : UInt64) :=
  countNear n x.dist x.id y.dist y.id y.usable

theorem near_spec (x : Site) (ys : List Site) :
    (ys.foldr (countSite x) 0).toNat = min 12 (ys.filter (earlierSite x)).length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have one (i : UInt64) :
        (countSite x y i).toNat = (if earlierSite x y then min 12 (i.toNat+1) else i.toNat)
        ∨ i.toNat > 12 := by
      simp only [countSite,countNear,earlierSite,Bool.and_eq_true,UInt64.lt_iff_toNat_lt,
        UInt64.reduceToNat,apply_ite UInt64.toNat,UInt64.toNat_add]
      grind
    rw [List.foldr_cons,List.filter_cons]
    have h := one (ys.foldr (countSite x) 0)
    split <;> simp_all only [List.length_cons] <;> grind

-- Heights in centifeet biased by 65536 ft. Distances in milli-NM.
-- Return the clearance margin in 1/200000 ft, biased by 10^12.
-- Unknown ground stops a confirmed radial. A field uses the full tapered reserve.
def glidePoint (start rate dist ground reserve field known : UInt64) : UInt64 × UInt64 :=
  let need := (if dist < 2000 then dist else 2000)*reserve
  let route := if field == 1 || need < 60000000 then need else 60000000
  let lost := 2*dist*rate
  let atStart := 2000*start
  let used := lost + 2000*ground
  let tag := if known != 1 then 3
    else if atStart < lost + 13027200000 || atStart < used + route then 0
    else if atStart < used + need then 1 else 2
  (1000000000000 + atStart - (used+route), tag)

def GlidePointModel (a v d g r f k : Nat) (p : UInt64 × UInt64) : Prop :=
  let need := min d 2000 * r
  let due := if f = 1 then need else min need 60000000
  let loss := 2*d*v
  let used := loss + 2000*g
  p.1.toNat + used + due = 1000000000000 + 2000*a ∧
    p.2.toNat = if k ≠ 1 then 3
      else if 2000*a < loss + 13027200000 ∨ 2000*a < used + due then 0
      else if used + need ≤ 2000*a then 2 else 1

theorem glide_point_spec (a v d g r f k : UInt64)
    (ha : a.toNat ≤ 20000000) (hv : v.toNat ≤ 5000000) (hd : d.toNat ≤ 80000)
    (hg : g.toNat ≤ 20000000) (hr : r.toNat ≤ 500000) :
    GlidePointModel a.toNat v.toNat d.toNat g.toNat r.toNat f.toNat k.toNat
      (glidePoint a v d g r f k) := by
  let n := (if d < 2000 then d else 2000)*r
  let u := if f == 1 || n < 60000000 then n else 60000000
  let z := 2*d*v
  let w := z + 2000*g
  have h1 : (if d < 2000 then d else (2000 : UInt64)).toNat = min d.toNat 2000 := by
    simp only [UInt64.lt_iff_toNat_lt,UInt64.reduceToNat]; split <;> (try simp only [UInt64.reduceToNat]) <;> omega
  have bn := Nat.mul_le_mul (Nat.min_le_right d.toNat 2000) hr
  have hn : n.toNat = min d.toNat 2000 * r.toNat := by
    simp only [n,UInt64.toNat_mul,h1]; omega
  have hu : u.toNat = if f.toNat = 1 then n.toNat else min n.toNat 60000000 := by
    simp only [u,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,← UInt64.toNat_inj,UInt64.lt_iff_toNat_lt,
      UInt64.reduceToNat]
    simp only [apply_ite UInt64.toNat,UInt64.reduceToNat]; grind
  have bz := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) hv
  have hz : z.toNat = 2*d.toNat*v.toNat := by
    simp only [z,UInt64.toNat_mul,UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (show 2*d.toNat < 2^64 by omega)]; omega
  have hw : w.toNat = z.toNat + 2000*g.toNat := by
    simp only [w,UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat]; omega
  have ub : u.toNat ≤ n.toNat := by rw [hu]; split <;> omega
  have margin : w+u ≤ 1000000000000 + 2000*a := by
    simp only [UInt64.le_iff_toNat_le,UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (show 2000*a.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (show 1000000000000+2000*a.toNat < 2^64 by omega)]
    omega
  change GlidePointModel _ _ _ _ _ _ _ (1000000000000 + 2000*a - (w+u),
    if k != 1 then 3 else if 2000*a < z + 13027200000 || 2000*a < w + u then 0
    else if 2000*a < w + n then 1 else 2)
  simp only [GlidePointModel,UInt64.toNat_sub_of_le _ _ margin,apply_ite UInt64.toNat,
    Bool.or_eq_true,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,bne_iff_ne,
    UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat,← hn,← hu,← hz,← hw]
  constructor
  · omega
  · grind

-- Reduce in reverse distance order. A blocker discards all subsequent hits.
def rayReach (tag dist tail : UInt64) : UInt64 :=
  if tag = 1 then tail else if tag = 2 then (if dist < tail then tail else dist) else 0

def rayStep (x : UInt64 × UInt64) (tail : UInt64) := rayReach x.1 x.2 tail

def safeHits (xs : List (UInt64 × UInt64)) :=
  ((xs.takeWhile (fun x => x.1 == 1 || x.1 == 2)).filter (fun x => x.1 == 2)).map Prod.snd

theorem reach_spec (xs : List (UInt64 × UInt64)) :
    (xs.foldr rayStep 0).toNat = ((safeHits xs).map UInt64.toNat).foldr max 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons]
    by_cases h : x.1 = 1
    · simpa [rayStep,rayReach,h,safeHits] using ih
    by_cases k : x.1 = 2
    · simp only [rayStep,rayReach,k,show (2 : UInt64) ≠ 1 by decide,ite_false,ite_true]
      have step (v w : UInt64) : (if v < w then w else v).toNat = max v.toNat w.toNat := by
        simp only [apply_ite UInt64.toNat,UInt64.lt_iff_toNat_lt]
        split <;> omega
      rw [step,ih]
      simp [safeHits,k]
    simp [rayStep,rayReach,h,k,safeHits]

def smoothRay (a b c : UInt64) : UInt64 :=
  let q := (a+2*b+c)/4
  if q < b then q else b

theorem smooth_spec (a b c : UInt64) (ha : a.toNat ≤ 80000) (hb : b.toNat ≤ 80000)
    (hc : c.toNat ≤ 80000) :
    (smoothRay a b c).toNat = min b.toNat ((a.toNat+2*b.toNat+c.toNat)/4) := by
  simp only [smoothRay,UInt64.lt_iff_toNat_lt]
  split <;> rename_i h <;>
    simp only [UInt64.toNat_div,UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat] at * <;> omega

end Horizon
