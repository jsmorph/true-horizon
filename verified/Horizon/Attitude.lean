module
public import Std
@[expose] public section
namespace Horizon

-- 0 no usable attitude, 1 pod, 2 panel. The caller times uninterrupted
-- pod health after the disagreement and consistency tests.
def attitude (pod panel previous goodMs : UInt64) : UInt64 :=
  if pod = 1 && (previous ≠ 2 || panel ≠ 1 || goodMs ≥ 3000) then 1
  else if panel = 1 then 2 else 0

theorem attitude_spec (p c s t : UInt64) :
    let out := attitude p c s t
    (out = 0 ↔ p ≠ 1 ∧ c ≠ 1) ∧
    (out = 1 ↔ p = 1 ∧ (c ≠ 1 ∨ s ≠ 2 ∨ 3000 ≤ t.toNat)) ∧
    (out = 2 ↔ c = 1 ∧ (p ≠ 1 ∨ (s = 2 ∧ t.toNat < 3000))) := by
  simp [attitude, ge_iff_le, UInt64.le_iff_toNat_le]
  grind

-- A successful propagation moves the state clock even if a subsequent
-- observation is withheld. Result kind 0 old, 1 prediction, 2 correction.
def epoch (start stop available propagation observation : UInt64) : UInt64 × UInt64 :=
  if start < stop && stop ≤ available && propagation = 0 then
    (stop, if observation = 0 then 2 else 1)
  else (start, 0)

theorem epoch_spec (s t n p o : UInt64) :
    let out := epoch s t n p o
    let ok := s < t ∧ t ≤ n ∧ p = 0
    (out.1 = if ok then t else s) ∧
    (out.2 = 0 ↔ ¬ ok) ∧ (out.2 = 1 ↔ ok ∧ o ≠ 0) ∧
    (out.2 = 2 ↔ ok ∧ o = 0) ∧ (s ≤ n → s ≤ out.1 ∧ out.1 ≤ n) := by
  simp [epoch, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  grind

-- Angles in millidegrees. 'decrease' indicates a negative change.
def rotate (base decrease amount : UInt64) : UInt64 :=
  if decrease = 1 then (base + 360000 - amount) % 360000
  else (base + amount) % 360000

theorem rotate_spec (b d a : UInt64) (hb : b.toNat < 360000) (ha : a.toNat ≤ 360000) :
    let r := (rotate b d a).toNat
    r < 360000 ∧
    r = (b.toNat + (if d = 1 then 360000 - a.toNat else a.toNat)) % 360000 := by
  have h : a ≤ b + 360000 := by
    simp [UInt64.le_iff_toNat_le, UInt64.toNat_add]; omega
  simp only [rotate, apply_ite UInt64.toNat, UInt64.toNat_mod,
    UInt64.toNat_sub_of_le _ _ h, UInt64.toNat_add, UInt64.reduceToNat]
  split <;> omega

-- Scalar correction of one independent reference. P and R in mdeg².
-- Positive observation variance required. Exact antipodal tie goes clockwise.
def correctHeading (base observed p r : UInt64) : UInt64 × UInt64 :=
  let cw := (observed + 360000 - base) % 360000
  let back := if cw > 180000 then 1 else 0
  let nu := if back = 1 then 360000 - cw else cw
  if r = 0 then (base,0) else if nu * nu > 25 * (p+r) then (base,0)
  else (rotate base back ((p * nu) / (p+r)),1)

def Arc (a b : Nat) : Nat := (b + 360000 - a) % 360000

theorem correction_spec (b z p r : UInt64) (hb : b.toNat < 360000)
    (hz : z.toNat < 360000) (hp : p.toNat ≤ 10000000000) (hr : r.toNat ≤ 10000000000) :
    let cw := Arc b.toNat z.toNat
    let delta := min cw (360000-cw)
    let out := correctHeading b z p r
    let step := p.toNat * delta / (p.toNat + r.toNat)
    (out.2 = 1 ↔ r ≠ 0 ∧ delta*delta ≤ 25*(p.toNat + r.toNat)) ∧
    (out.2 = 0 → out.1 = b) ∧
    (out.2 = 1 → step ≤ delta ∧ out.1.toNat =
      (b.toNat + (if cw > 180000 then 360000-step else step)) % 360000) := by
  let c := (z + 360000 - b) % 360000
  let d : UInt64 := if c > 180000 then 1 else 0
  let u : UInt64 := if d = 1 then 360000 - c else c
  have hz' : b ≤ z + 360000 := by simp [UInt64.le_iff_toNat_le, UInt64.toNat_add]; omega
  have hc : c.toNat = Arc b.toNat z.toNat := by
    simp [c, Arc, UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ hz', UInt64.toNat_add]
    omega
  have hcl : c.toNat < 360000 := by rw [hc]; exact Nat.mod_lt _ (by decide)
  have hcu : c ≤ 360000 := by rw [UInt64.le_iff_toNat_le]; exact Nat.le_of_lt hcl
  have hd : d = 1 ↔ Arc b.toNat z.toNat > 180000 := by
    simp [d, gt_iff_lt, UInt64.lt_iff_toNat_lt, hc]
  have hu : u.toNat = min (Arc b.toNat z.toNat) (360000 - Arc b.toNat z.toNat) := by
    simp [u, apply_ite UInt64.toNat, hd, UInt64.toNat_sub_of_le _ _ hcu, hc]
    split <;> omega
  have hl : u.toNat ≤ 180000 := by omega
  have hn : u.toNat*u.toNat ≤ 32400000000 := Nat.mul_le_mul hl hl
  have ht : p.toNat*u.toNat ≤ 1800000000000000 := Nat.mul_le_mul hp hl
  have hs : (p+r).toNat = p.toNat+r.toNat := by simp [UInt64.toNat_add]; omega
  have test : u*u > 25*(p+r) ↔ 25*(p.toNat+r.toNat) < u.toNat*u.toNat := by
    simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_mul, hs, UInt64.reduceToNat]
    omega
  let inc := p * u / (p+r)
  have hi : inc.toNat = p.toNat*u.toNat / (p.toNat+r.toNat) := by
    simp only [inc, UInt64.toNat_div, UInt64.toNat_mul, hs, Nat.mod_eq_of_lt
      (show p.toNat*u.toNat < 2^64 by omega)]
  have bound : inc.toNat ≤ u.toNat := by
    rw [hi]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have rot := (rotate_spec b d inc hb (by omega)).2
  have out : correctHeading b z p r = (if r = 0 then (b,0) else
        if u*u > 25*(p+r) then (b,0) else (rotate b d inc,1)) := rfl
  simp only [out, ← hu, ← hi, test, ← hd]
  by_cases hrz : r = 0
  · simp [hrz]
  by_cases gate : 25*(p.toNat+r.toNat) < u.toNat*u.toNat
  · simp [hrz,gate,Nat.not_le_of_lt gate]
  · simp [hrz,gate,Nat.le_of_not_lt gate,bound,rot]

-- One-axis projection used with delayed estimates. rate in mdeg/s, dt in
-- microseconds, output magnitude in microdegrees, error in nanodegrees.
def project (rate dt error prior : UInt64) : UInt64 × UInt64 :=
  ((rate * dt + 500) / 1000, prior + error * dt + 500)

theorem projection_spec (v t e q : UInt64) (hv : v.toNat ≤ 1000000)
    (ht : t.toNat ≤ 1000000) (he : e.toNat ≤ 1000000) (hq : q.toNat ≤ 1000000000000000) :
    let out := project v t e q
    let area := v.toNat*t.toNat
    out.1.toNat * 1000 ≤ area + 500 ∧ area ≤ out.1.toNat * 1000 + 500 ∧
    out.2.toNat = q.toNat + e.toNat*t.toNat + 500 := by
  have h : v.toNat*t.toNat ≤ 1000000000000 := Nat.mul_le_mul hv ht
  have g : e.toNat*t.toNat ≤ 1000000000000 := Nat.mul_le_mul he ht
  simp only [project, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_mul, UInt64.reduceToNat]
  omega

-- One induction step for a signed error enclosure in nanodegrees. The rate
-- error premise includes within-sample motion, calibration and quantization.
-- It is a premise about the data, not a conclusion about an IMU.
theorem accumulated_error (v t e q : UInt64) (hv : v.toNat ≤ 1000000)
    (ht : t.toNat ≤ 1000000) (he : e.toNat ≤ 1000000) (hq : q.toNat ≤ 1000000000000000)
    (neg : Bool) (previous integrated : Int)
    (prior : - (q.toNat : Int) ≤ previous ∧ previous ≤ (q.toNat : Int))
    (sensor :
      let nominal := ((v.toNat*t.toNat : Nat) : Int)
      let uncertainty := ((e.toNat*t.toNat : Nat) : Int)
      let residual := (if neg then -nominal else nominal) - integrated
      (-uncertainty) ≤ residual ∧ residual ≤ uncertainty) :
    let z := project v t e q
    let step := ((z.1.toNat*1000 : Nat) : Int)
    let next := previous + (if neg then -step else step) - integrated
    (-(z.2.toNat : Int)) ≤ next ∧ next ≤ (z.2.toNat : Int) := by
  have h := projection_spec v t e q hv ht he hq
  cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] at sensor ⊢ <;> omega

end Horizon
