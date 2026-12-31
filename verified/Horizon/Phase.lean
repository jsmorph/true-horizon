module
public import Std
@[expose] public section
namespace Horizon

-- Each update consumes the interval since the preceding observation. Keep
-- timestamps out of the state so that 0 is a perfectly ordinary clock tick.
def tick32 (before now : UInt64) : UInt64 :=
  if before ≤ now then now - before else 4294967296 - before + now

theorem tick_spec (b n : UInt64) (x dt : Nat)
    (hb : b.toNat = x % 4294967296) (hn : n.toNat = (x+dt) % 4294967296)
    (hd : dt < 4294967296) : (tick32 b n).toNat = dt := by
  have small : b ≤ 4294967296 := by rw [UInt64.le_iff_toNat_le]; simp; omega
  unfold tick32
  split
  · rename_i h
    rw [UInt64.toNat_sub_of_le _ _ h]
    rw [UInt64.le_iff_toNat_le] at h
    omega
  · rename_i h
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ small]
    rw [UInt64.le_iff_toNat_le] at h
    simp only [UInt64.reduceToNat]
    omega

-- Phase 0 idle, 1 qualifying, 2 active. Age is time in the uninterrupted
-- run for 1, and time since last positive evidence for 2.
def watch (phase age dt positive : UInt64) : UInt64 × UInt64 :=
  if phase = 2 && age + dt < 4000 then
    (2, if positive = 1 then 0 else age + dt)
  else if positive ≠ 1 then (0,0)
  else if phase = 1 && dt ≤ 1500 then
    (if age + dt ≥ 1000 then (2,0) else (1,age+dt))
  else (1,0)

def WatchInv (s a : UInt64) : Prop :=
  (s = 0 ∧ a = 0) ∨ (s = 1 ∧ a.toNat < 1000) ∨ (s = 2 ∧ a.toNat < 4000)

def WatchStep (s a dt p : UInt64) (out : UInt64 × UInt64) : Prop :=
  let t := a.toNat + dt.toNat
  let keep := s = 2 ∧ t < 4000
  let run := s = 1 ∧ dt.toNat ≤ 1500
  WatchInv out.1 out.2 ∧
  (out.1 = 2 ↔ keep ∨ (p = 1 ∧ run ∧ 1000 ≤ t)) ∧
  (out.1 = 0 ↔ p ≠ 1 ∧ ¬keep) ∧
  (out.2.toNat = if (keep ∧ p ≠ 1) ∨ (run ∧ p = 1 ∧ t < 1000) then t else 0)

theorem watch_spec (s a d p : UInt64) (hs : WatchInv s a)
    (hd : d.toNat < 4294967296) : WatchStep s a d p (watch s a d p) := by
  have ha : a.toNat < 4000 := by unfold WatchInv at hs; grind
  have h : (a+d).toNat = a.toNat+d.toNat := by rw [UInt64.toNat_add]; omega
  simp only [WatchStep, watch, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, h, UInt64.reduceToNat]
  unfold WatchInv
  grind

-- Speeds in tenths of a knot, AGL in whole ft clipped at zero. Sensor
-- words have a +1 offset (0 unavailable); flyingKt10 is unshifted.
def fastEnough (state ias gs height flyingKt10 : UInt64) : UInt64 :=
  have limit := if state = 2 then flyingKt10 - 50 else flyingKt10
  if ias > limit + 1 || gs > limit + 1 ||
    (ias = 0 && gs > 251 && height > (if state = 2 then 6 else 201)) then 1 else 0

def Fast (s i g h f : UInt64) : Prop :=
  let limit := f.toNat - (if s = 2 then 50 else 0)
  limit < max (i.toNat - 1) (g.toNat - 1) ∨
    (i = 0 ∧ 250 < g.toNat - 1 ∧ (if s = 2 then 5 else 200) < h.toNat - 1)

theorem fast_spec (s i g h f : UInt64) (lo : 50 ≤ f) (hi : f.toNat ≤ 3000) :
    fastEnough s i g h f = 1 ↔ Fast s i g h f := by
  have hf := UInt64.toNat_sub_of_le f 50 lo
  rw [UInt64.le_iff_toNat_le] at lo
  simp at hf lo
  by_cases fly : s = 2 <;>
    simp [Fast, fastEnough, fly, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, hf] <;> grind

-- One plus elapsed ms, saturated. A zero count means no preceding run.
def blindRun (age dt fast height : UInt64) : UInt64 :=
  if fast ≠ 1 || height ≠ 0 then 0 else if age = 0 then 1
  else if age + dt ≥ 10001 then 10001 else age + dt

def BlindStep (a d f h y : UInt64) : Prop :=
  let running := f = 1 ∧ h = 0
  y.toNat ≤ 10001 ∧ (y = 0 ↔ ¬running) ∧
  (y = 10001 ↔ running ∧ a ≠ 0 ∧ 10000 ≤ (a.toNat - 1) + d.toNat) ∧
  (running → y.toNat - 1 = if a = 0 then 0 else min 10000 (a.toNat-1 + d.toNat))

theorem blind_spec (a d f h : UInt64) (ha : a.toNat ≤ 10001) (hd : d.toNat < 4294967296) :
    BlindStep a d f h (blindRun a d f h) := by
  have he : (a+d).toNat = a.toNat + d.toNat := by rw [UInt64.toNat_add]; omega
  simp only [BlindStep, blindRun, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le,
    UInt64.le_iff_toNat_le, he, UInt64.reduceToNat]
  grind

-- Instantaneous evidence, followed separately by the state-change dwell.
def evidence (s i g h fast blind : UInt64) : UInt64 :=
  if fast = 1 && (h > (if s = 2 then 6 else 11) || blind = 10001) then 2
  else if ((i ≠ 0 || g ≠ 0) && fast ≠ 1 && h ≤ 100) ||
    (h ≠ 0 && h ≤ (if s = 2 then 6 else 11)) then 1 else 0

theorem evidence_spec (s i g h f b : UInt64) (valid : h ≠ 0 → b = 0) :
    let y := evidence s i g h f b
    let high := (if s = 2 then 5 else 10) < h.toNat - 1
    (y = 2 ↔ f = 1 ∧ (high ∨ (h = 0 ∧ b = 10001))) ∧
    (y = 1 ↔ ((i ≠ 0 ∨ g ≠ 0) ∧ f ≠ 1 ∧ h.toNat - 1 < 100) ∨ (h ≠ 0 ∧ ¬high)) ∧
    (y = 0 ∨ y = 1 ∨ y = 2) := by
  by_cases fly : s = 2 <;>
    simp [evidence, fly, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] <;> grind

def confirmFlight (state candidate age dt seen : UInt64) : UInt64 × UInt64 × UInt64 :=
  if seen = 0 || seen = state then (state,state,0)
  else if state = 0 || (candidate = seen && age + dt ≥ 1000) then (seen,seen,0)
  else (state,seen,if candidate = seen then age + dt else 0)

theorem confirm_spec (s c a d x : UInt64) (ha : a.toNat < 1000) (hd : d.toNat < 4294967296) :
    let y := confirmFlight s c a d x
    let change := x ≠ 0 ∧ x ≠ s
    let ready := s = 0 ∨ (c = x ∧ 1000 ≤ a.toNat + d.toNat)
    y.1 = (if change ∧ ready then x else s) ∧
    y.2.1 = (if change then x else s) ∧ y.2.2.toNat < 1000 ∧
    y.2.2.toNat = (if change ∧ ¬ready ∧ c = x then a.toNat+d.toNat else 0) := by
  have he : (a+d).toNat = a.toNat + d.toNat := by rw [UInt64.toNat_add]; omega
  simp only [confirmFlight, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
    UInt64.le_iff_toNat_le, he, UInt64.reduceToNat]
  grind

end Horizon
