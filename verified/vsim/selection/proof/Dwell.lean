import vsim.selection.proof.Decision
open P4 GlideRV
namespace VSIM.Selection
set_option maxHeartbeats 3000000

theorem top (u : Time) : u.us < 18446744073709551616 := by
  have := UInt32.toNat_lt u.hi
  have := UInt32.toNat_lt u.lo
  unfold Time.us
  omega

theorem missed_iff (x : Words) :
    missed x = true ↔ (time x 9).us + 500000 < (now x).us ∧ x 8 ≠ 0 := by
  have := top (time x 9)
  have := top (now x)
  simp only [missed,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,← Bool.not_eq_true,
    Time.lt_iff,Time.plus_exact,UInt32.reduceToNat]
  apply and_congr_left
  intro
  omega

theorem elapsed (a b : Time) :
    (!(a.plus 3000000).earlier a && !b.earlier (a.plus 3000000)) = true ↔
    a.us + 3000000 ≤ b.us := by
  have := top a
  have := top b
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Time.lt_iff,
    Time.plus_exact,UInt32.reduceToNat]
  omega

-- Replay has an optional, unbounded start time. A new alignment starts
-- a fresh interval even if the prior pair was in agreement.
def restart (x : Words) := newer x 0 || newer x 1
def since (old : Option Nat) (x : Words) :=
  if restart x then (now x).us else old.getD (now x).us
def hold (old : Option Nat) (x : Words) :=
  comparing x && decide ((now x).us < since old x + 3000000)
def advance (old : Option Nat) (x : Words) :=
  if hold old x then some (since old x) else none
def timer (xs : List Words) := xs.foldl advance none
def stored (x : Words) := if x 22 == 1 then some (time x 23).us else none

theorem waiting_iff (x : Words) : waiting x = hold (stored x) x := by
  simp only [waiting]
  rw [Bool.and_assoc (carry x)]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,elapsed,
    hold,Bool.and_eq_true,decide_eq_true_eq]
  unfold carry since restart stored
  cases u : (x 22 == 1) <;> cases a : newer x 0 <;> cases b : newer x 1 <;>
    simp [Option.getD] <;> try omega
  exact fun h => .inl h

theorem saved_timer {x y} (s : StepRule x y) :
    stored y = advance (stored x) x := by
  have wait : y 22 = flag (waiting x) := field s 22 (by decide)
  have lo : y 23 = if carry x then x 23 else x 27 := field s 23 (by decide)
  have hi : y 24 = if carry x then x 24 else x 28 := field s 24 (by decide)
  have stamp : time y 23 = if carry x then time x 23 else now x := by
    change Time.mk (y 23) (y 24) = _
    rw [lo,hi]
    split <;> rfl
  unfold advance
  rw [← waiting_iff,stored,wait,stamp]
  cases h : waiting x
  · rfl
  · have cmp : comparing x = true := ((Bool.and_eq_true _ _).mp h).1
    unfold since restart stored carry
    cases u : (x 22 == 1) <;> cases a : newer x 0 <;> cases b : newer x 1 <;>
      simp [flag,cmp]

theorem Program.dwell {p : Program} {b start xs x} (r : p.init b start) (path : p.Runs start xs x) :
    stored x = timer xs := by
  induction path with
  | nil =>
    have f : start 22 = 0 := field (initialized r) 22 (by decide)
    simp [stored,f,timer]
  | push _ c ih => rw [saved_timer (refines c),ih,timer,timer,List.foldl_append]; rfl

theorem Program.hysteresis {p : Program} {b start xs x y} (r : p.init b start)
    (path : p.Runs start xs x) (c : p.call x y) (ok : agrees x = true) :
    chosenFields y = if backup x && decide ((now x).us < since (timer xs) x + 3000000)
      then fromLane x 1 else fromLane x 0 := by
  rw [preference (refines c) ok,waiting_iff,dwell r path]
  simp [hold,comparing,ok]
end VSIM.Selection
