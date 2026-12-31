module
public import Std
@[expose] public section
namespace Horizon

-- Cause IDs encode priority. 0 absent, 1 warning, 2 step-down, 3 bank,
-- 4 altitude-hold deviation. The two altitude causes may share display text.
def live (warning stepDown bank hold : UInt64) : UInt64 :=
  if warning = 1 then 1 else if stepDown = 1 then 2 else
  if bank = 1 then 3 else if hold = 1 then 4 else 0

-- A retained advisory episode may be withdrawn by its producer, e.g. on
-- passing the fix. Warnings follow the live detector, never the hold timer.
def banner (cause previous eligible since now : UInt64) : UInt64 :=
  if eligible = 1 && 2 ≤ previous && previous ≤ 4 && since ≤ now then
    if now - since < 2000 then
      if cause = 0 || previous < cause then previous else cause
    else cause
  else cause

theorem priority (w s b h old e t n : UInt64) :
    let out := banner (live w s b h) old e t n
    (w = 1 → out = 1) ∧ (w ≠ 1 → s = 1 → out = 2) ∧
    (w ≠ 1 → s ≠ 1 → b = 1 → out = 2 ∨ out = 3) := by
  simp [live, banner, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  grind

theorem retention (c p e s n : UInt64) :
    let chosen := banner c p e s n
    (chosen = c ∨ chosen = p) ∧
    (chosen ≠ c ↔ e = 1 ∧ 2 ≤ p.toNat ∧ p.toNat ≤ 4 ∧
      s.toNat ≤ n.toNat ∧ n.toNat < s.toNat + 2000 ∧ (c = 0 ∨ p < c)) := by
  by_cases h : s ≤ n
  · have h' := UInt64.toNat_sub_of_le n s h
    rw [UInt64.le_iff_toNat_le] at h
    simp [banner, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, h, h']
    grind
  · rw [UInt64.le_iff_toNat_le] at h
    simp [banner, UInt64.le_iff_toNat_le, h]

-- Position source 0 none, 1 GPS, 2 dead reckoning. Returns separate
-- permissions for map, new traffic assessment, vertical path and glide search.
def permissions (src duration uncertainty spoof : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  if src = 1 && spoof = 0 then (1,1,1,1)
  else if src = 2 && duration < 1200000 then
    (1,0,if duration < 5000 then 1 else 0,if uncertainty < 1000 then 1 else 0)
  else (0,0,0,0)

theorem permissions_spec (s d u x : UInt64) :
    let gps := s = 1 ∧ x = 0
    let dr := s = 2 ∧ d.toNat < 1200000
    let v := permissions s d u x
    (v.1 = 1 ↔ gps ∨ dr) ∧ (v.2.1 = 1 ↔ gps) ∧
    (v.2.2.1 = 1 ↔ gps ∨ (dr ∧ d.toNat < 5000)) ∧
    (v.2.2.2 = 1 ↔ gps ∨ (dr ∧ u.toNat < 1000)) := by
  simp [permissions, UInt64.lt_iff_toNat_lt]
  grind

-- Directional modes roll=0, heading=1, navigation=2. Prior pilot request
-- is remembered across a source outage. A new selection wins this tick.
def lateral (requested reverted back dt hdg nav manual : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  let ok := if requested = 1 then hdg else if requested = 2 then nav else 0
  let elapsed := back + (if dt > 500 then 500 else dt)
  if requested = 0 then (0,0,0)
  else if ok = 1 then
    if manual = 1 || reverted = 0 || elapsed ≥ 1000 then (requested,0,0)
    else (0,1,elapsed)
  else (0,1,0)

theorem lateral_spec (q r b d h n m : UInt64) (hq : q.toNat ≤ 2) (hb : b.toNat < 1000) :
    let good := (q = 1 ∧ h = 1) ∨ (q = 2 ∧ n = 1)
    let resumed := m = 1 ∨ r = 0 ∨ b.toNat + min 500 d.toNat ≥ 1000
    let out := lateral q r b d h n m
    (out.1 ≠ 0 ↔ good ∧ resumed) ∧
    (out.1 ≠ 0 → out.1 = q) ∧
    (¬good → out.2.2 = 0) ∧ out.2.2.toNat < 1000 := by
  have qcases : q = 0 ∨ q = 1 ∨ q = 2 := by
    simp only [← UInt64.toNat_inj, UInt64.reduceToNat]
    omega
  have eqn : (b + (if d > 500 then 500 else d)).toNat = b.toNat + min 500 d.toNat := by
    simp [UInt64.toNat_add, apply_ite UInt64.toNat, gt_iff_lt, UInt64.lt_iff_toNat_lt]
    split <;> omega
  simp only [lateral, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le,
    UInt64.le_iff_toNat_le, eqn, UInt64.reduceToNat]
  rcases qcases with hq' | hq' | hq' <;> subst q <;> simp <;> grind

-- Vertical path command state. 0 off, 1 follow, 2 hold, 3 pitch.
-- An explicit new capture is required to leave the fallback after path loss.
def vertical (prior arm air path : UInt64) : UInt64 :=
  if arm = 1 && air = 1 && path = 1 then 1
  else if prior = 0 then 0
  else if air = 1 then
    if prior = 1 && path = 1 then 1 else 2
  else 3

theorem vertical_spec (v arm a p : UInt64) :
    let out := vertical v arm a p
    (out = 1 ↔ a = 1 ∧ p = 1 ∧ (arm = 1 ∨ v = 1)) ∧
    (v = 1 → a = 1 → p ≠ 1 → out = 2) ∧
    (v ≠ 0 → a ≠ 1 → out = 3) := by
  simp [vertical]
  grind

end Horizon
