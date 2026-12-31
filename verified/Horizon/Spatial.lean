module
public import Std
@[expose] public section
namespace Horizon

-- Longitude in millionths of a degree, shifted by 180 degrees. At
-- a half-turn accept either shortest direction. The result is biased.
def lonDelta (a b : UInt64) : UInt64 :=
  have span := b+360000000-a
  if span < 180000000 then span+360000000
  else if span > 540000000 then span-360000000 else span

theorem lon_delta_spec (a b : UInt64) (ha : a.toNat ≤ 360000000) (hb : b.toNat ≤ 360000000) :
    let out := (lonDelta a b).toNat
    180000000 ≤ out ∧ out ≤ 540000000 ∧
    (out+a.toNat = b.toNat ∨ out+a.toNat = b.toNat+360000000 ∨
      out+a.toNat = b.toNat+720000000) := by
  have h : (b+360000000).toNat = b.toNat+360000000 := by simp [UInt64.toNat_add]; omega
  have le : a ≤ b+360000000 := by rw [UInt64.le_iff_toNat_le]; omega
  have diff := UInt64.toNat_sub_of_le _ _ le
  simp only [lonDelta]
  split
  · rename_i e; rw [UInt64.lt_iff_toNat_lt] at e; simp only [UInt64.reduceToNat] at e
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  · rename_i e; rw [UInt64.lt_iff_toNat_lt] at e; simp only [UInt64.reduceToNat] at e
    split <;> rename_i g <;> rw [gt_iff_lt,UInt64.lt_iff_toNat_lt] at g <;>
      simp only [UInt64.reduceToNat] at g
    · have ok : 360000000 ≤ b+360000000-a := by rw [UInt64.le_iff_toNat_le]; simp; omega
      rw [UInt64.toNat_sub_of_le _ _ ok]; simp only [UInt64.reduceToNat]; omega
    · omega

def lonApply (origin delta : UInt64) : UInt64 :=
  (origin + delta) % 360000000

theorem lon_apply_spec (a d : UInt64) (ha : a.toNat ≤ 360000000) (hd : d.toNat ≤ 540000000) :
    (lonApply a d).toNat = (a.toNat + d.toNat) % 360000000 ∧
    (lonApply a d).toNat < 360000000 := by
  simp only [lonApply, UInt64.toNat_mod, UInt64.toNat_add, UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (show a.toNat+d.toNat < 18446744073709551616 by omega)]
  exact ⟨rfl,Nat.mod_lt _ (by decide)⟩

theorem lon_inverse (a b : UInt64) (ha : a.toNat ≤ 360000000) (hb : b.toNat ≤ 360000000) :
    (lonApply a (lonDelta a b)).toNat = b.toNat % 360000000 := by
  obtain ⟨_,hd,alt⟩ := lon_delta_spec a b ha hb
  rw [(lon_apply_spec a _ ha hd).1]
  omega

-- Squared chord in a sphere-centered Cartesian frame. All components
-- are biased by 10^7, including negative components and poles.
def squareDiff (a b : UInt64) : UInt64 :=
  if a ≥ b then (a-b)*(a-b) else (b-a)*(b-a)

def sqGap (a b : Nat) : Nat := (max a b - min a b)^2

theorem square_spec (a b : UInt64) (ha : a.toNat ≤ 20000000) (hb : b.toNat ≤ 20000000) :
    (squareDiff a b).toNat = sqGap a.toNat b.toNat ∧
    (squareDiff a b).toNat ≤ 400000000000000 := by
  have part (x y : UInt64) (h : y ≤ x) (bound : x.toNat ≤ 20000000) :
      ((x-y)*(x-y)).toNat = (x.toNat-y.toNat)^2 ∧
      ((x-y)*(x-y)).toNat ≤ 400000000000000 := by
    have k : x.toNat-y.toNat ≤ 20000000 := by omega
    have q := Nat.mul_le_mul k k
    rw [UInt64.toNat_mul,UInt64.toNat_sub_of_le _ _ h,Nat.pow_two]
    omega
  unfold squareDiff sqGap
  split
  · rename_i e
    have k := UInt64.le_iff_toNat_le.mp e
    rw [Nat.max_eq_left k, Nat.min_eq_right k]
    exact part a b e ha
  · rename_i e
    rw [ge_iff_le,UInt64.le_iff_toNat_le] at e
    have k : a.toNat ≤ b.toNat := by omega
    rw [Nat.max_eq_right k, Nat.min_eq_left k]
    exact part b a (UInt64.le_iff_toNat_le.mpr k) hb

def chord2 (x y z u v w : UInt64) : UInt64 :=
  squareDiff x u + squareDiff y v + squareDiff z w

theorem chord_spec (x y z u v w : UInt64)
    (hx : x.toNat ≤ 20000000) (hy : y.toNat ≤ 20000000) (hz : z.toNat ≤ 20000000)
    (hu : u.toNat ≤ 20000000) (hv : v.toNat ≤ 20000000) (hw : w.toNat ≤ 20000000) :
    (chord2 x y z u v w).toNat = sqGap x.toNat u.toNat + sqGap y.toNat v.toNat +
      sqGap z.toNat w.toNat := by
  have a := square_spec x u hx hu
  have b := square_spec y v hy hv
  have c := square_spec z w hz hw
  simp only [chord2, UInt64.toNat_add]
  omega

-- A half-open ray crossing. Order endpoints from low to high y.
-- Multiplying the interpolated x by the span avoids dividing or
-- rounding a crossing arbitrarily close to the query point.
def rising (a b c d x y : UInt64) : UInt64 :=
  if b ≤ y && y < d then
    (if x*(d-b) < a*(d-y) + c*(y-b) then 1 else 0)
  else 0

def RisingModel (a b c d x y : Nat) : Prop :=
  b ≤ y ∧ y < d ∧ x*(d-b) < a*(d-y) + c*(y-b)

theorem rising_spec (a b c d x y : UInt64) (ha : a.toNat ≤ 360000000)
    (hc : c.toNat ≤ 360000000) (hd : d.toNat ≤ 360000000) (hx : x.toNat ≤ 360000000) :
    rising a b c d x y = 1 ↔ RisingModel a.toNat b.toNat c.toNat d.toNat x.toNat y.toNat := by
  simp only [rising,Bool.and_eq_true,decide_eq_true_eq,RisingModel]
  split
  · rename_i h
    have yd := UInt64.lt_iff_toNat_lt.mp h.2
    have by' := UInt64.le_iff_toNat_le.mp h.1
    have le : b ≤ d := by rw [UInt64.le_iff_toNat_le]; omega
    have le' : y ≤ d := by rw [UInt64.le_iff_toNat_le]; omega
    have p := Nat.mul_le_mul hx (show d.toNat-b.toNat ≤ 360000000 by omega)
    have q := Nat.mul_le_mul ha (show d.toNat-y.toNat ≤ 360000000 by omega)
    have r := Nat.mul_le_mul hc (show y.toNat-b.toNat ≤ 360000000 by omega)
    simp [UInt64.lt_iff_toNat_lt,UInt64.toNat_mul,UInt64.toNat_add,
      UInt64.toNat_sub_of_le _ _ le,UInt64.toNat_sub_of_le _ _ le',
      UInt64.toNat_sub_of_le _ _ h.1,yd,by']
    omega
  · rename_i h; simp only [UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt] at h
    simp; grind

def edgeParity (a b c d x y prior : UInt64) : UInt64 :=
  if rising a b c d x y = 1 || rising c d a b x y = 1 then
    (if prior = 1 then 0 else 1)
  else prior

structure Point where
  x : UInt64
  y : UInt64
  hx : x.toNat ≤ 360000000
  hy : y.toNat ≤ 360000000

def crossesRay (p : Point) (e : Point × Point) : Prop :=
  let test (a b : Point) := RisingModel a.x.toNat a.y.toNat b.x.toNat b.y.toNat p.x.toNat p.y.toNat
  test e.1 e.2 ∨ test e.2 e.1

instance (p : Point) (e : Point × Point) : Decidable (crossesRay p e) := by
  unfold crossesRay RisingModel; dsimp; infer_instance

def toggleEdge (p : Point) (e : Point × Point) (prev : UInt64) : UInt64 :=
  edgeParity e.1.x e.1.y e.2.x e.2.y p.x p.y prev

theorem edges_spec (p : Point) (es : List (Point × Point)) :
    (es.foldr (toggleEdge p) 0 = 1 ↔ (es.filter (fun e => decide (crossesRay p e))).length % 2 = 1) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have hit : (rising e.1.x e.1.y e.2.x e.2.y p.x p.y = 1 ∨
        rising e.2.x e.2.y e.1.x e.1.y p.x p.y = 1) ↔ crossesRay p e := by
      rw [rising_spec _ _ _ _ _ _ e.1.hx e.2.hx e.2.hy p.hx,
        rising_spec _ _ _ _ _ _ e.2.hx e.1.hx e.1.hy p.hx]
      rfl
    rw [List.foldr_cons, List.filter_cons]
    unfold toggleEdge at *
    by_cases h : crossesRay p e <;> simp [edgeParity,hit,h] at * <;> grind

-- Exact crossing coordinate along an increasing x path. Reverse
-- descending edges once before calling. The caller can sort fractions
-- and form all the spans without an eight-crossing buffer.
def rayCut (a b c d y : UInt64) : UInt64 × UInt64 :=
  if b ≤ y && y < d then (a*(d-y)+c*(y-b),d-b) else (0,0)

def CutModel (a b c d y : Nat) (q : UInt64 × UInt64) : Prop :=
  (q.2.toNat > 0 ↔ b ≤ y ∧ y < d) ∧
  (q.2.toNat > 0 → q.2.toNat + b = d ∧ q.1.toNat = a*(d-y)+c*(y-b)) ∧
  (∀ x : Nat, RisingModel a b c d x y ↔ x*q.2.toNat < q.1.toNat)

theorem cut_spec (a b c d y : UInt64) (ha : a.toNat ≤ 360000000)
    (hc : c.toNat ≤ 360000000) (hd : d.toNat ≤ 360000000) :
    CutModel a.toNat b.toNat c.toNat d.toNat y.toNat (rayCut a b c d y) := by
  unfold rayCut
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have yd := UInt64.lt_iff_toNat_lt.mp h.2
    have by' := UInt64.le_iff_toNat_le.mp h.1
    have le : b ≤ d := by rw [UInt64.le_iff_toNat_le]; omega
    have le' : y ≤ d := by rw [UInt64.le_iff_toNat_le]; omega
    have q := Nat.mul_le_mul ha (show d.toNat-y.toNat ≤ 360000000 by omega)
    have r := Nat.mul_le_mul hc (show y.toNat-b.toNat ≤ 360000000 by omega)
    have u : (a*(d-y)+c*(y-b)).toNat =
        a.toNat*(d.toNat-y.toNat)+c.toNat*(y.toNat-b.toNat) := by
      simp [UInt64.toNat_mul,UInt64.toNat_add,UInt64.toNat_sub_of_le _ _ le',
        UInt64.toNat_sub_of_le _ _ h.1]; omega
    simp [CutModel,RisingModel,UInt64.toNat_sub_of_le _ _ le,u,by',yd]
    omega
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt] at h
    simp [CutModel,RisingModel]; grind

end Horizon
