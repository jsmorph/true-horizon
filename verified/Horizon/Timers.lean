module
public import Std
@[expose] public section
namespace Horizon

-- Advisory state 0 idle, 1 timing, 2 active. Explicit state makes 0 ms
-- usable. 'last' is the time of the last threat, not the last frame.
def trafficLatch (state since last now danger : UInt64) : UInt64 × UInt64 × UInt64 :=
  if danger = 1 then
    let start := if state = 0 || now - last > 1500 then now else since
    (if state = 2 || now - start ≥ 1000 then 2 else 1, start, now)
  else if now - last ≥ 4000 then (0,0,0) else (state,since,last)

theorem traffic_latch_spec (s b t n d : UInt64) (first : b ≤ t) (latest : t ≤ n) :
    let out := trafficLatch s b t n d
    let continuous := s ≠ 0 ∧ n.toNat ≤ t.toNat + 1500
    (out.1 = 2 ↔ (s = 2 ∧ (d = 1 ∨ n.toNat < t.toNat + 4000)) ∨
      (d = 1 ∧ continuous ∧ b.toNat + 1000 ≤ n.toNat)) ∧
    (d = 1 → out.2 = (if continuous then b else n,n)) ∧
    (d ≠ 1 → t.toNat + 4000 ≤ n.toNat → out = (0,0,0)) ∧
    out.2.1.toNat ≤ out.2.2.toNat ∧ out.2.2.toNat ≤ n.toNat := by
  have before : b ≤ n := UInt64.le_iff_toNat_le.mpr
    (Nat.le_trans (UInt64.le_iff_toNat_le.mp first) (UInt64.le_iff_toNat_le.mp latest))
  have ht := UInt64.toNat_sub_of_le n t latest
  have hb := UInt64.toNat_sub_of_le n b before
  rw [UInt64.le_iff_toNat_le] at first latest
  by_cases go : s = 0 ∨ n.toNat > t.toNat + 1500
  · have reset : s = 0 ∨ n.toNat - t.toNat > 1500 := by grind
    simp [trafficLatch, gt_iff_lt, ge_iff_le, UInt64.lt_iff_toNat_lt,
      UInt64.le_iff_toNat_le, ht, reset]
    grind
  · have keep : ¬(s = 0 ∨ n.toNat - t.toNat > 1500) := by grind
    simp [trafficLatch, gt_iff_lt, ge_iff_le, UInt64.lt_iff_toNat_lt,
      UInt64.le_iff_toNat_le, ht, keep, hb]
    grind

-- A guided final with a valid path supplies the raise and clear margins.
-- A jump is a new capture episode. 'low' is the nonnegative deficit in ft.
def pathCaution (valid jump inBand low raise clear away captured state since now : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  let past := if jump = 1 then 0 else captured
  let prior := if jump = 1 then 0 else state
  let seen := if low < clear then 1 else past
  if valid ≠ 1 then (0,0,0)
  else if inBand ≠ 1 then (0,past,0)
  else if prior = 2 then (if low < clear then (0,seen,0) else (2,seen,since))
  else if low > raise && (seen = 1 || away = 1) then
    let t := if prior = 1 && since ≤ now then since else now
    (if now - t ≥ 2000 then 2 else 1,seen,t)
  else (0,seen,0)

theorem path_caution_spec (v j band low r c a seen s b n : UInt64) (bounds : c ≤ r) :
    let out := pathCaution v j band low r c a seen s b n
    let old := j ≠ 1
    (out.1 = 2 ↔ v = 1 ∧ band = 1 ∧ old ∧
      ((s = 2 ∧ c ≤ low) ∨
       (s = 1 ∧ r < low ∧ (seen = 1 ∨ a = 1) ∧ b.toNat + 2000 ≤ n.toNat))) ∧
    (out.2.1 = 1 ↔ v = 1 ∧ ((old ∧ seen = 1) ∨ (band = 1 ∧ low < c))) ∧
    (v ≠ 1 → out = (0,0,0)) ∧
    (v = 1 → band = 1 → c ≤ low → r < low → a = 1 →
      s = 0 → out.1 = 1 ∧ out.2.2 = n) := by
  rw [UInt64.le_iff_toNat_le] at bounds
  by_cases h : b ≤ n
  · have hb := UInt64.toNat_sub_of_le n b h
    rw [UInt64.le_iff_toNat_le] at h
    simp [pathCaution, ge_iff_le, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
      h]
    grind
  · rw [UInt64.le_iff_toNat_le] at h
    simp [pathCaution, ge_iff_le, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, h]
    grind

end Horizon
