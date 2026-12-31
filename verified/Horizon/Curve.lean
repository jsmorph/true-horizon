module
public import Std
@[expose] public section
namespace Horizon

-- Millidegrees clockwise from north. A repeated endpoint denotes zero
-- sweep. A complete orbit needs an explicit lap state instead.
def arcTurn (a b right : UInt64) : UInt64 :=
  if right = 1 then (b+360000-a)%360000 else (a+360000-b)%360000

def turnNat (a b : Nat) (right : UInt64) : Nat :=
  if right = 1 then (b+360000-a)%360000 else (a+360000-b)%360000

theorem arc_turn_spec (a b r : UInt64) (ha : a.toNat < 360000) (hb : b.toNat < 360000) :
    (arcTurn a b r).toNat = turnNat a.toNat b.toNat r ∧ (arcTurn a b r).toNat < 360000 := by
  have diff (x y : UInt64) (hx : x.toNat < 360000) (hy : y.toNat < 360000) :
      ((x+360000-y)%360000).toNat = (x.toNat+360000-y.toNat)%360000 := by
    have e : (x+360000).toNat = x.toNat+360000 := by simp [UInt64.toNat_add]; omega
    have le : y ≤ x+360000 := UInt64.le_iff_toNat_le.mpr (by omega)
    simp [UInt64.toNat_mod,UInt64.toNat_sub_of_le _ _ le,e]
  simp only [arcTurn,turnNat]
  split
  · rw [diff b a hb ha]; exact ⟨rfl,Nat.mod_lt _ (by decide)⟩
  · rw [diff a b ha hb]; exact ⟨rfl,Nat.mod_lt _ (by decide)⟩

-- Use the copy of the bearing nearest the directed segment [0,span].
-- Split the unused sector at its midpoint, with ties on the exit side.
-- Result is the signed angle remaining plus 360000.
def arcLeft (span progress : UInt64) : UInt64 :=
  if 2*progress ≤ 360000+span then 360000+span-progress
  else 720000+span-progress

def Remaining (s p t : Nat) : Prop :=
  t ≤ 720000 ∧
  (p ≤ s → t = 360000+(s-p)) ∧
  (s < p → p-s ≤ 360000-p → t+(p-s) = 360000) ∧
  (s < p → 360000-p < p-s → t = 360000+s+(360000-p))

theorem arc_left_spec (a b : UInt64) (ha : a.toNat < 360000) (hb : b.toNat < 360000) :
    Remaining a.toNat b.toNat (arcLeft a b).toNat := by
  have e (x : UInt64) (h : x.toNat = 360000 ∨ x.toNat = 720000) :
      (x+a-b).toNat = x.toNat+a.toNat-b.toNat := by
    have le : b ≤ x+a := by simp [UInt64.le_iff_toNat_le,UInt64.toNat_add]; omega
    rw [UInt64.toNat_sub_of_le _ _ le,UInt64.toNat_add]; omega
  simp only [arcLeft,UInt64.le_iff_toNat_le,UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat]
  split
  · rw [e 360000 (Or.inl rfl)]; simp only [Remaining,UInt64.reduceToNat]; omega
  · rw [e 720000 (Or.inr rfl)]; simp only [Remaining,UInt64.reduceToNat]; omega

-- Radial distances in micro-NM. Cross-track is positive on the right
-- and biased by 200 NM. The tangent is the direction of travel.
def arcFrame (start finish radial right radius actual : UInt64) : UInt64 × UInt64 × UInt64 :=
  let span := arcTurn start finish right
  let p := arcTurn start radial right
  let track := (radial + (if right = 1 then 90000 else 270000))%360000
  let cross := if right = 1 then 200000000+radius-actual else 200000000+actual-radius
  (track,cross,arcLeft span p)

def ArcModel (a b p r u v : UInt64) (z : UInt64 × UInt64 × UInt64) : Prop :=
  z.1.toNat = (p.toNat + (if r = 1 then 90000 else 270000))%360000 ∧
  (if r = 1 then z.2.1.toNat + v.toNat = 200000000 + u.toNat
   else z.2.1.toNat + u.toNat = 200000000 + v.toNat) ∧
  Remaining (turnNat a.toNat b.toNat r) (turnNat a.toNat p.toNat r) z.2.2.toNat

theorem arc_frame_spec (a b p r u v : UInt64) (ha : a.toNat < 360000)
    (hb : b.toNat < 360000) (hp : p.toNat < 360000)
    (hu : u.toNat ≤ 200000000) (hv : v.toNat ≤ 200000000) :
    ArcModel a b p r u v (arcFrame a b p r u v) := by
  have span := arc_turn_spec a b r ha hb
  have pos := arc_turn_spec a p r ha hp
  simp only [ArcModel,arcFrame,← span.1,← pos.1]
  refine ⟨?_,?_,arc_left_spec _ _ span.2 pos.2⟩
  · split <;> simp [UInt64.toNat_mod,UInt64.toNat_add] <;> omega
  · have cross (x y : UInt64) (hx : x.toNat ≤ 200000000) (hy : y.toNat ≤ 200000000) :
        (200000000+x-y).toNat + y.toNat = 200000000+x.toNat := by
      have add : (200000000+x).toNat = 200000000+x.toNat := by simp [UInt64.toNat_add]; omega
      have le : y ≤ 200000000+x := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [UInt64.toNat_sub_of_le _ _ le]; omega
    split
    · exact cross u v hu hv
    · exact cross v u hv hu

-- Nearest micro-NM using pi ≈ 104348/33215. Discard already flown
-- distance only after unwrapping. No returning to a whole lap.
def arcDistance (radius left : UInt64) : UInt64 :=
  if left ≤ 360000 then 0
  else (radius*(left-360000)*104348+2989350000)/5978700000

def ArcDistance (r l q : Nat) : Prop :=
  (l ≤ 360000 → q = 0) ∧
  q*5978700000 ≤ r*(l-360000)*104348 + 2989350000 ∧
  r*(l-360000)*104348 < q*5978700000 + 2989350000

theorem arc_distance_spec (r l : UInt64) (hr : r.toNat ≤ 200000000)
    (hl : l.toNat ≤ 720000) : ArcDistance r.toNat l.toNat (arcDistance r l).toNat := by
  simp only [ArcDistance,arcDistance,UInt64.le_iff_toNat_le,UInt64.reduceToNat]
  split
  · rename_i h
    simp [Nat.sub_eq_zero_of_le h]
  · rename_i h
    have le : (360000 : UInt64) ≤ l := by simp [UInt64.le_iff_toNat_le]; omega
    have bd := Nat.mul_le_mul hr (show l.toNat-360000 ≤ 360000 by omega)
    simp only [UInt64.toNat_div,UInt64.toNat_add,UInt64.toNat_mul,UInt64.toNat_sub_of_le _ _ le,
      UInt64.reduceToNat]
    omega

end Horizon
