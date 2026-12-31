module
public import Horizon.Attitude
@[expose] public section
namespace Horizon

-- The caller passes the step and gate result from correctHeading, with
-- positive observation variance. A supported GPS estimate may stay
-- rejected beyond eight seconds. A compass has no such veto.
def referenceStep (prior observed corrected accepted age dt backed : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  if accepted = 1 then (corrected,0,0)
  else if age = 0 then (prior,1,0)
  else if age+dt > 8001 then
    (if backed = 1 then (prior,8002,0) else (observed,0,1))
  else (prior,age+dt,0)

def Reference (p z c ok a d b : UInt64) (out : UInt64 × UInt64 × UInt64) : Prop :=
  let elapsed := if a = 0 then 0 else a.toNat - 1 + d.toNat
  let reset := ok ≠ 1 ∧ b ≠ 1 ∧ elapsed > 8000
  (out.2.2 = 1 ↔ reset) ∧
    out.1 = (if ok = 1 then c else if reset then z else p) ∧
    out.2.1.toNat = (if ok = 1 ∨ reset then 0 else 1 + min 8001 elapsed) ∧
    out.2.1.toNat ≤ 8002

theorem reference_spec (p z c ok a d b : UInt64) (ha : a.toNat ≤ 8002)
    (hd : d.toNat < 4294967296) : Reference p z c ok a d b (referenceStep p z c ok a d b) := by
  have he : (a+d).toNat = a.toNat+d.toNat := by rw [UInt64.toNat_add]; omega
  have hz : a ≠ 0 ↔ 0 < a.toNat := by rw [Ne, ← UInt64.toNat_inj]; simp; omega
  simp only [referenceStep, Reference, gt_iff_lt, UInt64.lt_iff_toNat_lt, he, UInt64.reduceToNat]
  grind

-- The very first rejected report cannot replace a reference at any clock phase.
theorem first_outlier (p z v r d b : UInt64) (hp : p.toNat < 360000) (hz : z.toNat < 360000)
    (hv : v.toNat ≤ 10000000000) (hr : r.toNat ≤ 10000000000)
    (reject : let a := Arc p.toNat z.toNat
              25*(v.toNat+r.toNat) < min a (360000-a) * min a (360000-a)) :
    let y := correctHeading p z v r
    referenceStep p z y.1 y.2 0 d b = (p,1,0) := by
  have no : (correctHeading p z v r).2 ≠ 1 := by
    intro ok
    exact Nat.not_le.mpr reject (((correction_spec p z v r hp hz hv hr).1.mp ok).2)
  simp [referenceStep,no]

-- One plus elapsed continuous ground time in ms, capped at 3001.
-- Supply valid only once per usable GPS epoch, with a yaw sample.
def taxi (age dt ground valid speed rate sigma : UInt64) : UInt64 × UInt64 :=
  have run : UInt64 := if ground ≠ 1 then 0 else if age = 0 then 1
    else if age+dt ≥ 3001 then 3001 else age+dt
  (run, if run = 3001 && valid = 1 && speed ≥ 5 && rate ≤ 25 && sigma ≤ 15 then
      (if speed < 40 then 2 else 1) else 0)

theorem taxi_spec (a d g k s v r : UInt64) (ha : a.toNat ≤ 3001) (hd : d.toNat < 4294967296) :
    let out := taxi a d g k s v r
    let elapsed := if a = 0 then 0 else a.toNat-1+d.toNat
    let use := g = 1 ∧ elapsed ≥ 3000 ∧ k = 1 ∧ s.toNat ≥ 5 ∧ v.toNat ≤ 25 ∧ r.toNat ≤ 15
    out.1.toNat = (if g = 1 then 1 + min elapsed 3000 else 0) ∧
      (out.2 ≠ 0 ↔ use) ∧ (out.2 = 2 ↔ use ∧ s.toNat < 40) := by
  have he : (a+d).toNat = a.toNat+d.toNat := by rw [UInt64.toNat_add]; omega
  have hz : a ≠ 0 ↔ 0 < a.toNat := by rw [Ne, ← UInt64.toNat_inj]; simp; omega
  have full : a+d = 3001 ↔ a.toNat+d.toNat = 3001 := by rw [← UInt64.toNat_inj,he]; simp
  simp only [taxi, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, he, UInt64.reduceToNat]
  grind (splits := 15)

-- Time since start and each last report, in ms. Preserve presence
-- separately so a report at raw millisecond 0 is fresh.
def streamLost (elapsed gyro gAge accel aAge : UInt64) : UInt64 :=
  if elapsed < 3000 || (gyro = 1 && gAge < 1200) || (accel = 1 && aAge < 1200) then 0 else 1

theorem stream_spec (e g x a y : UInt64) :
    streamLost e g x a y = 1 ↔ 3000 ≤ e.toNat ∧ (g = 1 → 1200 ≤ x.toNat) ∧
      (a = 1 → 1200 ≤ y.toNat) := by
  simp [streamLost, UInt64.lt_iff_toNat_lt]; grind

def repeats (count same : UInt64) : UInt64 :=
  if same ≠ 1 then 0 else if count < 100 then count+1 else 100

theorem repeats_spec (n s : UInt64) :
    (repeats n s).toNat = (if s = 1 then min 100 (n.toNat+1) else 0) := by
  by_cases ok : s = 1
  · simp [repeats, ok, UInt64.lt_iff_toNat_lt, apply_ite UInt64.toNat, UInt64.toNat_add]
    split <;> omega
  · simp [repeats, ok]

def stuck (gyro accel : UInt64) : UInt64 :=
  if gyro ≥ 100 && accel ≥ 100 then 1 else 0

theorem stuck_spec (g a : UInt64) : stuck g a = 1 ↔ 100 ≤ min g.toNat a.toNat := by
  simp [stuck, ge_iff_le, UInt64.le_iff_toNat_le]; omega

end Horizon
