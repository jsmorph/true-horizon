module
public import Std
@[expose] public section
namespace Horizon

-- A timer carries 0 when idle, 1+elapsed ms when pending and 1+delay
-- when active. A missing observation breaks the run. Zero disables the
-- instantaneous override, zero delay gives a pure hysteresis switch.
def qualify (old dt valid value trip clear instant delay : UInt64) : UInt64 :=
  have full := delay+1
  if valid ≠ 1 then 0
  else if old = full then (if value > clear then full else 0)
  else if value ≤ trip then 0
  else if (instant ≠ 0 && value ≥ instant) || delay = 0 then full
  else if old = 0 then 1
  else if old + dt ≥ full then full else old + dt

def Qualification (a d ok x hi lo far wait out : UInt64) : Prop :=
  let up := a.toNat = wait.toNat + 1
  let past := (up ∧ lo < x) ∨ (¬up ∧ hi < x)
  let ready := up ∨ wait = 0 ∨ (far ≠ 0 ∧ far ≤ x) ∨
    (a ≠ 0 ∧ wait.toNat ≤ a.toNat - 1 + d.toNat)
  out.toNat ≤ wait.toNat + 1 ∧
  (out ≠ 0 ↔ ok = 1 ∧ past) ∧
  (out.toNat = wait.toNat + 1 ↔ ok = 1 ∧ past ∧ ready) ∧
  (0 < out.toNat → out.toNat ≤ wait.toNat →
    out.toNat = if a = 0 then 1 else a.toNat + d.toNat)

theorem qualify_spec (a d ok x hi lo far wait : UInt64)
    (ha : a.toNat ≤ wait.toNat + 1) (hw : wait.toNat ≤ 10000) (hd : d.toNat < 4294967296) :
    Qualification a d ok x hi lo far wait (qualify a d ok x hi lo far wait) := by
  have he : (a+d).toNat = a.toNat+d.toNat := by rw [UInt64.toNat_add]; omega
  have hf : (wait+1).toNat = wait.toNat+1 := by simp [UInt64.toNat_add]; omega
  have hu : a = wait+1 ↔ a.toNat = wait.toNat+1 := by rw [← hf, UInt64.toNat_inj]
  have hp (w : UInt64) : w ≠ 0 ↔ 0 < w.toNat := by
    rw [Ne, ← UInt64.toNat_inj]; simp; omega
  have za := hp a
  have zw := hp wait
  have zs := hp (a+d)
  have zf := hp (wait+1)
  simp only [Qualification, qualify, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    ge_iff_le, gt_iff_lt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, hu, he, hf]
  grind

-- Recovery ids 5 pitch down, 6 roll left, 7 roll right, 8 unusual,
-- 9 pitch up. The retained roll direction is relevant only past 150°.
def recovery (bank right high vertical limit low steep previous : UInt64) : UInt64 :=
  if vertical = 1 then 8
  else if high = 1 then (if bank < 179 then 5 else 8)
  else if limit = 1 || (low = 1 && steep = 1) then
    if (previous = 6 || previous = 7) && bank > 150 then previous
    else if bank ≥ 179 then 8 else if right = 1 then 6 else 7
  else if low = 1 then 9 else 0

theorem recovery_spec (b r h v l n s p : UInt64) :
    let out := recovery b r h v l n s p
    let turn := v ≠ 1 ∧ h ≠ 1 ∧ (l = 1 ∨ (n = 1 ∧ s = 1))
    let keep := (p = 6 ∨ p = 7) ∧ 150 < b.toNat
    (out = 0 ↔ v ≠ 1 ∧ h ≠ 1 ∧ l ≠ 1 ∧ n ≠ 1) ∧
    (out = 5 ↔ v ≠ 1 ∧ h = 1 ∧ b.toNat < 179) ∧
    (out = 9 ↔ v ≠ 1 ∧ h ≠ 1 ∧ l ≠ 1 ∧ n = 1 ∧ s ≠ 1) ∧
    (out = 8 ↔ v = 1 ∨ (179 ≤ b.toNat ∧ (h = 1 ∨ (turn ∧ ¬keep)))) ∧
    (out = 6 ∨ out = 7 ↔ turn ∧ (keep ∨ b.toNat < 179)) ∧
    (turn → keep → out = p) ∧
    (turn → ¬keep → b.toNat < 179 → out = if r = 1 then 6 else 7) := by
  simp only [recovery, ge_iff_le, gt_iff_lt, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
  grind (splits := 16)

-- Positive keys are ten times the one-based order of the alert table.
-- The inserted step-down cause uses 285 (ALTITUDE) or 175 (before
-- TRAFFIC, the panel's live order). Hold deviation stays at 290.
def prefer (a b : UInt64) : UInt64 :=
  if a = 0 || (b ≠ 0 && b < a) then b else a

def Best (a b y : UInt64) : Prop :=
  (y = a ∨ y = b) ∧ (y = 0 ↔ a = 0 ∧ b = 0) ∧
  (a ≠ 0 → y ≤ a) ∧ (b ≠ 0 → y ≤ b)

theorem prefer_spec (a b : UInt64) : Best a b (prefer a b) := by
  simp [Best, prefer, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  grind

def flightCaution (early step high bank low hold : UInt64) : UInt64 :=
  have fix := if step = 1 then (if early = 1 then 175 else 285) else 0
  have tilt := if high = 1 then 260 else if bank = 1 then 270 else if low = 1 then 280 else 0
  prefer fix (prefer tilt (if hold = 1 then 290 else 0))

theorem caution_spec (e f h b l a : UInt64) :
    let y := flightCaution e f h b l a
    (y = 175 ↔ f = 1 ∧ e = 1) ∧
    (y = 285 ↔ f = 1 ∧ e ≠ 1 ∧ h ≠ 1 ∧ b ≠ 1 ∧ l ≠ 1) ∧
    (y = 260 ↔ h = 1 ∧ ¬(f = 1 ∧ e = 1)) ∧
    (y = 270 ↔ b = 1 ∧ h ≠ 1 ∧ ¬(f = 1 ∧ e = 1)) ∧
    (y = 280 ↔ l = 1 ∧ b ≠ 1 ∧ h ≠ 1 ∧ ¬(f = 1 ∧ e = 1)) ∧
    (y = 290 ↔ a = 1 ∧ f ≠ 1 ∧ h ≠ 1 ∧ b ≠ 1 ∧ l ≠ 1) ∧
    (y = 0 ↔ a ≠ 1 ∧ f ≠ 1 ∧ h ≠ 1 ∧ b ≠ 1 ∧ l ≠ 1) := by
  by_cases step : f = 1 <;> by_cases high : h = 1 <;>
    simp [flightCaution, prefer, step, high] <;> grind (splits := 16)

-- Hold an eligible caution for up to two seconds. The same key order
-- applies to both live and retained candidates. Zero denotes no cause.
def displayCause (liveKey old eligible age : UInt64) : UInt64 :=
  if eligible = 1 && old ≥ 100 && old ≤ 360 && age < 2000 then prefer liveKey old
  else liveKey

theorem display_spec (x y e t : UInt64) :
    let result := displayCause x y e t
    (result = x ∨ result = y) ∧ (x ≠ 0 → result ≤ x) ∧
    (result ≠ x ↔ e = 1 ∧ 100 ≤ y.toNat ∧ y.toNat ≤ 360 ∧ t.toNat < 2000 ∧
      (x = 0 ∨ y < x)) := by
  simp [displayCause, prefer, ge_iff_le, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  grind

end Horizon
