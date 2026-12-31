module
public import Std
@[expose] public section
namespace Horizon

-- Velocities in milliknots. Direction components in ppm biased by one.
-- Airborne GPS already screened for validity, time alignment and
-- interference. Zero means there is no eligible air solution.
def seedSpeed (ground pod sigma : UInt64) : UInt64 :=
  if ground < 20000 || sigma > 15000 then 0
  else if pod < 40000 then ground else pod

theorem seed_spec (v t s : UInt64) :
    (seedSpeed v t s).toNat = if v.toNat ≥ 20000 ∧ s.toNat ≤ 15000 then
      (if t.toNat ≥ 40000 then t.toNat else v.toNat) else 0 := by
  simp only [seedSpeed,apply_ite UInt64.toNat,Bool.or_eq_true,decide_eq_true_eq,
    gt_iff_lt,UInt64.lt_iff_toNat_lt,UInt64.reduceToNat]
  grind

def windAxis (ground air track heading : UInt64) : UInt64 :=
  let positive := 2000000000000+ground*track+air*1000000
  let negative := air*heading+ground*1000000
  (positive-negative+500000)/1000000

def AxisModel (g a t h w : Nat) : Prop :=
  let offset := (g : Int)*((t : Int)-1000000) - (a : Int)*((h : Int)-1000000)
  let scaled := ((w : Int)-2000000)*1000000
  w ≤ 4000000 ∧ scaled-500000 ≤ offset ∧ offset < scaled+500000

theorem axis_spec (g a t h : UInt64) (hg : g.toNat ≤ 1000000) (ha : a.toNat ≤ 1000000)
    (ht : t.toNat ≤ 2000000) (hh : h.toNat ≤ 2000000) :
    AxisModel g.toNat a.toNat t.toNat h.toNat (windAxis g a t h).toNat := by
  have gt := Nat.mul_le_mul hg ht
  have ah := Nat.mul_le_mul ha hh
  have gt' := Nat.mul_le_mul_left g.toNat ht
  have ah' := Nat.mul_le_mul_left a.toNat hh
  have e : (2000000000000+g*t+a*1000000).toNat =
      2000000000000+g.toNat*t.toNat+a.toNat*1000000 := by
    simp only [UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat,
      Nat.mod_eq_of_lt (show g.toNat*t.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (show a.toNat*1000000 < 2^64 by omega),
      Nat.mod_eq_of_lt (show 2000000000000+g.toNat*t.toNat < 2^64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
  have n : (a*h+g*1000000).toNat = a.toNat*h.toNat+g.toNat*1000000 := by
    simp only [UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat,
      Nat.mod_eq_of_lt (show a.toNat*h.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (show g.toNat*1000000 < 2^64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
  have le : a*h+g*1000000 ≤ 2000000000000+g*t+a*1000000 := by
    rw [UInt64.le_iff_toNat_le,e,n]
    omega
  have eq : (windAxis g a t h).toNat = (2000000000000+g.toNat*t.toNat+a.toNat*1000000-
      (a.toNat*h.toNat+g.toNat*1000000)+500000)/1000000 := by
    simp only [windAxis,UInt64.toNat_div,UInt64.toNat_add,e,n,
      UInt64.toNat_sub_of_le _ _ le,UInt64.reduceToNat]
    omega
  simp only [AxisModel,Int.mul_sub,← Int.natCast_mul,eq]
  omega

def windSquare (w : UInt64) : UInt64 :=
  let x := if w ≤ 2000000 then 2000000-w else w-2000000
  x*x

def windGap (w : Nat) := max w 2000000 - min w 2000000

theorem wind_square_spec (w : UInt64) (hw : w.toNat ≤ 4000000) :
    (windSquare w).toNat = windGap w.toNat * windGap w.toNat ∧
    (windSquare w).toNat ≤ 4000000000000 := by
  let x := if w ≤ 2000000 then 2000000-w else w-2000000
  have h : x.toNat = windGap w.toNat := by
    unfold x windGap
    split
    · rename_i e; rw [UInt64.toNat_sub_of_le _ _ e]
      simp only [UInt64.le_iff_toNat_le,UInt64.reduceToNat] at e ⊢; omega
    · rename_i e
      simp only [UInt64.le_iff_toNat_le,UInt64.reduceToNat] at e
      have le : (2000000 : UInt64) ≤ w := by simp [UInt64.le_iff_toNat_le]; omega
      rw [UInt64.toNat_sub_of_le _ _ le]; simp; omega
  have b : x.toNat ≤ 2000000 := by unfold windGap at h; omega
  have p := Nat.mul_le_mul b b
  change (x*x).toNat = _ ∧ (x*x).toNat ≤ _
  rw [UInt64.toNat_mul,Nat.mod_eq_of_lt (by omega),h]
  exact ⟨rfl,by rw [← h]; exact p⟩

-- Apply the same plausibility rule on initialization and subsequent epochs.
def windUsable (air north east : UInt64) : UInt64 :=
  if 30000 ≤ air && windSquare north+windSquare east ≤ 10000000000 then 1 else 0

def WindModel (a n e : Nat) : Prop :=
  30000 ≤ a ∧ windGap n * windGap n + windGap e * windGap e ≤ 10000000000

theorem wind_usable_spec (a n e : UInt64) (hn : n.toNat ≤ 4000000) (he : e.toNat ≤ 4000000) :
    windUsable a n e = 1 ↔ WindModel a.toNat n.toNat e.toNat := by
  have x := wind_square_spec n hn
  have y := wind_square_spec e he
  simp [windUsable,WindModel,UInt64.le_iff_toNat_le,UInt64.toNat_add,← x.1,← y.1]
  omega

-- Reference status 0 missing, 1 excluded, 2 available. Ages are actual
-- elapsed milliseconds, variances in squared millidegrees. Use 'apart'
-- for an unresolved disagreement between two known references.
def headingSource (yaw cs ca cp gs ga gp apart : UInt64) : UInt64 :=
  let c := cs = 2 && ca < 60000
  let g := gs = 2 && ga < 60000
  if yaw ≠ 1 then 0
  else if apart = 1 && c then (if cp > 225000000 then 2 else 3)
  else if c && g && cp < 225000000 && gp < 225000000 then 5
  else if g && (!c || gp ≤ cp) then (if gp > 225000000 then 2 else 4)
  else if c then (if cp > 225000000 then 2 else 3)
  else if cs ≠ 0 || gs ≠ 0 then 2 else 1

def SourceModel (y c t p g u q a z : UInt64) : Prop :=
  let compass := c = 2 ∧ t < 60000
  let gps := g = 2 ∧ u < 60000
  let both := compass ∧ gps ∧ a ≠ 1 ∧ p < 225000000 ∧ q < 225000000
  let useGps := gps ∧ (¬compass ∨ (a ≠ 1 ∧ q ≤ p))
  (z = 0 ↔ y ≠ 1) ∧
  (z = 1 ↔ y = 1 ∧ c = 0 ∧ g = 0) ∧
  (z = 5 ↔ y = 1 ∧ both) ∧
  (z = 4 ↔ y = 1 ∧ ¬both ∧ useGps ∧ q ≤ 225000000) ∧
  (z = 3 ↔ y = 1 ∧ ¬both ∧ ¬useGps ∧ compass ∧ p ≤ 225000000) ∧
  (z = 2 ↔ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3 ∧ z ≠ 4 ∧ z ≠ 5)

set_option maxHeartbeats 1000000 in
theorem source_spec (y c t p g u q a : UInt64) :
    SourceModel y c t p g u q a (headingSource y c t p g u q a) := by
  simp only [SourceModel,headingSource,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,gt_iff_lt,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,← UInt64.toNat_inj,
    UInt64.reduceToNat]
  grind (splits := 40)

-- Compare the unrounded wind magnitude at initialization. The host
-- supplies 1-cos(track-heading) in ppm. Resolving the triangle before
-- rounding its axes keeps a collinear 100 kt wind exactly on the limit.
def seedWind (g a bend : UInt64) : UInt64 :=
  let gap := if g < a then a-g else g-a
  let norm := gap*gap*1000000 + 2*g*a*bend
  if 30000 ≤ a && norm ≤ 10000000000000000 then 1 else 0

def SeedWindModel (g a b : Nat) : Prop :=
  let d := max g a - min g a
  30000 ≤ a ∧ d*d*1000000 + 2*g*a*b ≤ 10000000000000000

theorem seed_wind_spec (g a b : UInt64) (hg : g.toNat ≤ 1000000) (ha : a.toNat ≤ 1000000)
    (hb : b.toNat ≤ 2000000) : seedWind g a b = 1 ↔ SeedWindModel g.toNat a.toNat b.toNat := by
  let d := if g < a then a-g else g-a
  have hd : d.toNat = max g.toNat a.toNat - min g.toNat a.toNat := by
    unfold d
    split
    · rename_i h; have := UInt64.lt_iff_toNat_lt.mp h
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
    · rename_i h
      simp only [UInt64.lt_iff_toNat_lt] at h
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
  have h : d.toNat ≤ 1000000 := by omega
  have x := Nat.mul_le_mul h h
  have y := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hg) ha
  have z := Nat.mul_le_mul y hb
  have first : (d*d*1000000).toNat = d.toNat*d.toNat*1000000 := by
    simp only [UInt64.toNat_mul,UInt64.reduceToNat,Nat.mod_eq_of_lt
      (show d.toNat*d.toNat < 2^64 by omega)]
    omega
  have second : (2*g*a*b).toNat = 2*g.toNat*a.toNat*b.toNat := by
    simp only [UInt64.toNat_mul,UInt64.reduceToNat,Nat.mod_eq_of_lt
      (show 2*g.toNat < 2^64 by omega),Nat.mod_eq_of_lt (show 2*g.toNat*a.toNat < 2^64 by omega)]
    omega
  have sum : (d*d*1000000+2*g*a*b).toNat =
      d.toNat*d.toNat*1000000+2*g.toNat*a.toNat*b.toNat := by
    rw [UInt64.toNat_add,first,second,Nat.mod_eq_of_lt (by omega)]
  change (if 30000 ≤ a && d*d*1000000+2*g*a*b ≤ 10000000000000000 then (1 : UInt64) else 0) = 1 ↔ _
  simp [SeedWindModel,UInt64.le_iff_toNat_le,sum,hd]

theorem collinear_seed (g a : Nat) (ha : 30000 ≤ a) :
    SeedWindModel g a 0 ↔ max g a - min g a ≤ 100000 := by
  let d := max g a - min g a
  simp only [SeedWindModel,ha,true_and,Nat.mul_zero,Nat.add_zero]
  change d*d*1000000 ≤ 10000000000000000 ↔ d ≤ 100000
  by_cases small : d ≤ 100000
  · have := Nat.mul_le_mul small small
    omega
  · have large : 100001 ≤ d := by omega
    have := Nat.mul_le_mul large large
    omega

end Horizon
