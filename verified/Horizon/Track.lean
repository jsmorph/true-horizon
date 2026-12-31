module
public import Std
@[expose] public section
namespace Horizon

-- A signed product without signed machine instructions. Positions use
-- micro-NM with bias 200 NM. Course components use ppm with bias 1.
def trackProd (a u : UInt64) : UInt64 :=
  a*u+400000000000000-(1000000*a+200000000*u)

def shiftPos (a : UInt64) : Int := (a.toNat : Int)-200000000
def shiftUnit (u : UInt64) : Int := (u.toNat : Int)-1000000

theorem track_prod_spec (a u : UInt64) (ha : a.toNat ≤ 400000000) (hu : u.toNat ≤ 2000000) :
    ((trackProd a u).toNat : Int) - 200000000000000 = shiftPos a * shiftUnit u ∧
    (trackProd a u).toNat ≤ 400000000000000 := by
  have bd := Nat.mul_le_mul ha hu
  have box : 1000000*a.toNat+200000000*u.toNat ≤ a.toNat*u.toNat+400000000000000 ∧
      a.toNat*u.toNat ≤ 1000000*a.toNat+200000000*u.toNat := by
    by_cases x : a.toNat ≤ 200000000 <;> by_cases y : u.toNat ≤ 1000000
    · have := Nat.mul_le_mul x y
      have := Nat.mul_le_mul_right u.toNat x
      omega
    · have := Nat.mul_le_mul_right u.toNat x
      have := Nat.mul_le_mul_left a.toNat (show 1000000 ≤ u.toNat by omega)
      rw [Nat.mul_comm a.toNat 1000000] at *
      omega
    · have := Nat.mul_le_mul_left a.toNat y
      have := Nat.mul_le_mul_right u.toNat (show 200000000 ≤ a.toNat by omega)
      rw [Nat.mul_comm a.toNat 1000000] at *
      omega
    · have := Nat.mul_le_mul_left a.toNat (show 1000000 ≤ u.toNat by omega)
      have := Nat.mul_le_mul_right u.toNat ha
      have := Nat.mul_le_mul_left a.toNat hu
      rw [Nat.mul_comm a.toNat 1000000,Nat.mul_comm a.toNat 2000000] at *
      omega
  have le : 1000000*a+200000000*u ≤ a*u+400000000000000 := by
    simp only [UInt64.le_iff_toNat_le,UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat]; omega
  simp only [trackProd,UInt64.toNat_sub_of_le _ _ le,UInt64.toNat_add,UInt64.toNat_mul,
    UInt64.reduceToNat,shiftPos,shiftUnit,Int.sub_mul,Int.mul_sub,← Int.natCast_mul]
  constructor <;> omega

-- Displacement from the reference fix to the aircraft, and the
-- (east,north) course vector. Return signed right offset and to-go.
def trackLine (x y u v : UInt64) : UInt64 × UInt64 :=
  (trackProd x v+400000000000000-trackProd y u,
   800000000000000-(trackProd x u+trackProd y v))

def trackWord (x : UInt64) : Int := (x.toNat : Int)-400000000000000

def LineModel (x y u v : UInt64) (p : UInt64 × UInt64) : Prop :=
  trackWord p.1 = shiftPos x * shiftUnit v - shiftPos y * shiftUnit u ∧
  trackWord p.2 = -(shiftPos x * shiftUnit u + shiftPos y * shiftUnit v)

theorem line_spec (x y u v : UInt64) (hx : x.toNat ≤ 400000000) (hy : y.toNat ≤ 400000000)
    (hu : u.toNat ≤ 2000000) (hv : v.toNat ≤ 2000000) :
    LineModel x y u v (trackLine x y u v) := by
  have a := track_prod_spec x v hx hv
  have b := track_prod_spec y u hy hu
  have c := track_prod_spec x u hx hu
  have d := track_prod_spec y v hy hv
  have le : trackProd y u ≤ trackProd x v+400000000000000 := by
    simp only [UInt64.le_iff_toNat_le,UInt64.toNat_add,UInt64.reduceToNat]; omega
  have le' : trackProd x u+trackProd y v ≤ 800000000000000 := by
    simp only [UInt64.le_iff_toNat_le,UInt64.toNat_add,UInt64.reduceToNat]; omega
  simp only [LineModel,trackWord,trackLine,UInt64.toNat_sub_of_le _ _ le,
    UInt64.toNat_sub_of_le _ _ le',UInt64.toNat_add,UInt64.reduceToNat]
  constructor <;> omega

-- Use both endpoint projections so that rounding the unit vector cannot
-- move either endpoint to the wrong side of the leg. The starting
-- point is open and the destination is closed. The side limit is 2.5 NM.
def joinAhead (cross remaining origin length course track : UInt64) : UInt64 :=
  let turn := (track+360000-course)%360000
  if 50000 ≤ length && 400000000000000 ≤ remaining &&
      origin < 400000000000000 &&
      397500000000000 ≤ cross && cross ≤ 402500000000000 &&
      (turn < 90000 || 270000 < turn) then 1 else 0

def JoinModel (c d o l a t : UInt64) : Prop :=
  50000 ≤ l.toNat ∧ 0 ≤ trackWord d ∧ trackWord o < 0 ∧
  -2500000000000 ≤ trackWord c ∧ trackWord c ≤ 2500000000000 ∧
  ((t.toNat+360000-a.toNat)%360000 < 90000 ∨ 270000 < (t.toNat+360000-a.toNat)%360000)

theorem join_ahead_spec (c d o l a t : UInt64)
    (ha : a.toNat < 360000) (ht : t.toNat < 360000) :
    joinAhead c d o l a t = 1 ↔ JoinModel c d o l a t := by
  have e : (t+360000).toNat = t.toNat+360000 := by simp [UInt64.toNat_add]; omega
  have le : a ≤ t+360000 := UInt64.le_iff_toNat_le.mpr (by omega)
  simp [joinAhead,JoinModel,trackWord,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,
    UInt64.toNat_mod,UInt64.toNat_sub_of_le _ _ le,e]
  omega

end Horizon
