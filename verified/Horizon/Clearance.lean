module
public import Horizon.Paths
@[expose] public section
namespace Horizon

-- Sloping arrival envelope in fifths of a foot. Range in 0.01 NM.
def ceiling5 (d : UInt64) : UInt64 :=
  if d ≤ 500 then 9500 else if d ≥ 1500 then 17500 else 9500 + 8*(d-500)

theorem ceiling_spec (d : UInt64) :
    (ceiling5 d).toNat = 5*1900 + 8*(min d.toNat 1500 - 500) := by
  by_cases e : d ≤ 500
  · simp [ceiling5,e]; rw [UInt64.le_iff_toNat_le] at e; simp at e; omega
  · have le : 500 ≤ d := by rw [UInt64.le_iff_toNat_le] at e ⊢; omega
    simp [ceiling5,e,ge_iff_le,UInt64.le_iff_toNat_le, UInt64.toNat_add,
      UInt64.toNat_mul, UInt64.toNat_sub_of_le d 500 le, apply_ite UInt64.toNat]
    rw [UInt64.le_iff_toNat_le] at le; simp at le; split <;> omega

def arriving (known d h angle held inbound : UInt64) : UInt64 :=
  if known = 1 && d ≤ (if held = 1 then 1520 else 1500) &&
    (inbound = 1 || angle < (if held = 1 then 1000 else 900)) &&
    5*h ≤ ceiling5 d + (if held = 1 then 500 else 0) then 1 else 0

def Arrival (k d h a w i : UInt64) : Prop :=
  k = 1 ∧ d.toNat ≤ 1500 + (if w = 1 then 20 else 0) ∧
    (i = 1 ∨ a.toNat < 900 + (if w = 1 then 100 else 0)) ∧
    5*h.toNat ≤ 5*(1900 + (if w = 1 then 100 else 0)) + 8*(min d.toNat 1500 - 500)

theorem arriving_spec (k d h a w i : UInt64) (hh : h.toNat ≤ 1000000) :
    arriving k d h a w i = 1 ↔ Arrival k d h a w i := by
  have b : min d.toNat 1500 ≤ 1500 := Nat.min_le_right _ _
  have h5 : (5*h).toNat = 5*h.toNat := by simp [UInt64.toNat_mul]; omega
  have add : (ceiling5 d + 500).toNat = (ceiling5 d).toNat + 500 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt] <;> simp [ceiling_spec] <;> omega
  by_cases old : w = 1 <;>
    simp [arriving, Arrival, old, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
      h5, add, ceiling_spec] <;> omega

-- Return availability and height in 1/42 ft, an exact common grid
-- for all four linear segments at hundredth-NM input resolution.
def floor42 (d : UInt64) : UInt64 × UInt64 :=
  if d < 50 || d > 1500 then (0,0)
  else if d ≤ 200 then (1,42*(d-50))
  else if d ≤ 500 then (1,21*(d+100))
  else if d ≤ 1200 then (1,12600+6*(d-500))
  else (1,16800+14*(d-1200))

def FloorModel (d : Nat) (y : UInt64 × UInt64) : Prop :=
  let h := y.2.toNat
  (y.1 = 1 ↔ 50 ≤ d ∧ d ≤ 1500) ∧ (y.1 ≠ 1 → y = (0,0)) ∧
  (50 ≤ d → d ≤ 200 → 150*h = 42*150*(d-50)) ∧
  (200 ≤ d → d ≤ 500 → 300*h = 42*(300*150 + 150*(d-200))) ∧
  (500 ≤ d → d ≤ 1200 → 700*h = 42*(700*300 + 100*(d-500))) ∧
  (1200 ≤ d → d ≤ 1500 → 300*h = 42*(300*400 + 100*(d-1200))) ∧
  h ≤ 42*500

theorem premature_floor_spec (d : UInt64) : FloorModel d.toNat (floor42 d) := by
  unfold floor42
  split
  · rename_i h
    simp [gt_iff_lt, UInt64.lt_iff_toNat_lt] at h
    simp [FloorModel]; omega
  · rename_i h
    simp [gt_iff_lt, UInt64.lt_iff_toNat_lt] at h
    have lo : 50 ≤ d := by rw [UInt64.le_iff_toNat_le]; simp; omega
    split
    · rename_i end1; rw [UInt64.le_iff_toNat_le] at end1; simp at end1
      simp [FloorModel, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ lo]; (repeat rw [Nat.mod_eq_of_lt (by omega)]); omega
    · rename_i end1; rw [UInt64.le_iff_toNat_le] at end1; simp at end1
      split
      · rename_i end2; rw [UInt64.le_iff_toNat_le] at end2; simp at end2
        simp [FloorModel, UInt64.toNat_mul, UInt64.toNat_add]; (repeat rw [Nat.mod_eq_of_lt (by omega)]); omega
      · rename_i end2; rw [UInt64.le_iff_toNat_le] at end2; simp at end2
        have l : 500 ≤ d := by rw [UInt64.le_iff_toNat_le]; simp; omega
        split
        · rename_i end3; rw [UInt64.le_iff_toNat_le] at end3; simp at end3
          simp [FloorModel, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ l]; (repeat rw [Nat.mod_eq_of_lt (by omega)]); omega
        · rename_i end3; rw [UInt64.le_iff_toNat_le] at end3; simp at end3
          have l' : 1200 ≤ d := by rw [UInt64.le_iff_toNat_le]; simp; omega
          simp [FloorModel, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ l']; (repeat rw [Nat.mod_eq_of_lt (by omega)]); omega

-- Margins in tenths of a millimetre. Add 15 m to the imminent
-- climb-out threshold only when a warning is already held.
def buffers (p down held : UInt64) : UInt64 × UInt64 × UInt64 :=
  have descending : UInt64 := if p = 1 || p = 2 then 304800 else 609600
  have level : UInt64 := if p = 1 then 457200 else if p = 2 then 304800 else 762000
  have warning : UInt64 := if down = 1 then descending else 150000
  (if down = 1 then descending else level, warning, if held = 1 then warning+150000 else warning)

theorem buffers_spec (p d h : UInt64) :
    let y := buffers p d h
    let sinkFt := if p = 1 ∨ p = 2 then 100 else 200
    let levelFt := if p = 1 then 150 else if p = 2 then 100 else 250
    y.1.toNat = 3048 * (if d = 1 then sinkFt else levelFt) ∧
    y.2.1.toNat = (if d = 1 then 3048*sinkFt else 15*10000) ∧
    y.2.2.toNat = y.2.1.toNat + (if h = 1 then 15*10000 else 0) ∧
    y.1.toNat ≤ 762000 ∧ y.2.2.toNat ≤ 762000 := by
  by_cases a : p = 1 <;> by_cases b : p = 2 <;> by_cases c : d = 1 <;> by_cases e : h = 1 <;>
    simp [buffers, a, b, c, e]

-- Numerator in feet, common denominator 14945334600. A single
-- expression retains sub-foot margins until the final comparison.
def recoveryHeight (margin sink lead : UInt64) : UInt64 :=
  4903325*margin + sink*lead*249088910 + sink*sink*258064

def HeightModel (m v t n : Nat) : Prop :=
  -- n/Q = m/3048 + v*t/60 + (v/60)² * 0.3048/(2*0.25*9.80665).
  n * (3048*60*3600*196133) =
    14945334600 * (m*60*3600*196133 + v*t*3048*3600*196133 + v*v*3048*60*12192)

theorem height_spec (m v t : UInt64) (hm : m.toNat ≤ 762000) (hv : v.toNat ≤ 30000)
    (ht : t.toNat ≤ 6) : HeightModel m.toNat v.toNat t.toNat (recoveryHeight m v t).toNat := by
  have vt := Nat.mul_le_mul hv ht
  have vv := Nat.mul_le_mul hv hv
  simp only [HeightModel, recoveryHeight, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
  repeat rw [Nat.mod_eq_of_lt (by omega)]
  omega

-- Additional height over the initial vertical rate times t, cm scaled
-- by 313812800. Delta = max(0, target - current) in cm/s.
def pullGain (delta t lead : UInt64) : UInt64 :=
  if t ≤ lead then 0 else
    have x := t-lead
    if x*196133 ≤ delta*800 then x*x*38468153689
    else delta*x*313812800 - delta*delta*640000

def GainModel (d t l n : Nat) : Prop :=
  let x := t-l
  (196133*x ≤ 800*d → 1600*n = 313812800*196133*(x*x)) ∧
  (800*d ≤ 196133*x → 196133*n + 313812800*400*(d*d) = 313812800*196133*(d*x))

theorem gain_spec (d t l : UInt64) (hd : d.toNat ≤ 20000) (ht : t.toNat ≤ 80) :
    GainModel d.toNat t.toNat l.toNat (pullGain d t l).toNat := by
  unfold pullGain
  split
  · rename_i e; rw [UInt64.le_iff_toNat_le] at e
    simp [GainModel, Nat.sub_eq_zero_of_le e]; grind
  · rename_i e; rw [UInt64.le_iff_toNat_le] at e
    have le : l ≤ t := by rw [UInt64.le_iff_toNat_le]; omega
    let x := t.toNat-l.toNat
    have hx : x ≤ 80 := by unfold x; omega
    have xx := Nat.mul_le_mul hx hx
    have dd := Nat.mul_le_mul hd hd
    have dx := Nat.mul_le_mul hd hx
    have a : (t-l).toNat = x := UInt64.toNat_sub_of_le _ _ le
    have test : (t-l)*196133 ≤ d*800 ↔ 196133*x ≤ 800*d.toNat := by
      simp [UInt64.le_iff_toNat_le, UInt64.toNat_mul, a]; (repeat rw [Nat.mod_eq_of_lt (by omega)]); omega
    have dist : (d*(t-l)*313812800).toNat = d.toNat*x*313812800 := by
      simp [UInt64.toNat_mul, a]; (repeat rw [Nat.mod_eq_of_lt (by omega)]); omega
    have cost : (d*d*640000).toNat = d.toNat*d.toNat*640000 := by
      simp [UInt64.toNat_mul]; (repeat rw [Nat.mod_eq_of_lt (by omega)]); omega
    simp only [test, GainModel, show t.toNat - l.toNat = x from rfl]
    split
    · rename_i p
      simp only [UInt64.toNat_mul, UInt64.reduceToNat, a]
      repeat rw [Nat.mod_eq_of_lt (by omega)]
      refine ⟨by intros; omega, fun equal => ?_⟩
      have same : 196133*x = 800*d.toNat := by omega
      have q := congrArg (fun z => z*z) same
      have w := congrArg (fun z => d.toNat*z) same
      grind
    · rename_i p
      have b : d.toNat*d.toNat*640000 ≤ d.toNat*x*313812800 := by
        have q := Nat.mul_le_mul_left d.toNat (Nat.le_of_not_ge p)
        rw [Nat.mul_left_comm, Nat.mul_left_comm d.toNat 196133] at q
        omega
      have fits : d*d*640000 ≤ d*(t-l)*313812800 := by
        rw [UInt64.le_iff_toNat_le, cost, dist]; exact b
      rw [UInt64.toNat_sub_of_le _ _ fits, dist, cost]
      omega

end Horizon
