module
public import Std
@[expose] public section
namespace Horizon

-- Aligned with the six StepKind values. A fix marked as the missed
-- approach point is handled by missedPoint, never by fly-by sequencing.
-- Distances are milli-NM. Negative along-track remainder clips to zero.
def fixAction (remaining distance lead over map : UInt64) : UInt64 :=
  if remaining < 500 && distance > 2500 && (map ≠ 1 || remaining ≠ 0) then 2
  else if map = 1 then 0
  else if distance < 2500 && remaining ≤ (if over = 1 then 0 else lead) then 1 else 0

theorem fix_action_spec (x d l o m : UInt64) :
    let y := fixAction x d l o m
    (y = 1 ↔ m ≠ 1 ∧ d.toNat < 2500 ∧ (x.toNat ≤ l.toNat ∧ o ≠ 1 ∨ x = 0)) ∧
    (y = 2 ↔ x.toNat < 500 ∧ 2500 < d.toNat ∧ (m ≠ 1 ∨ x ≠ 0)) := by
  have z : x = 0 ↔ x.toNat = 0 := by rw [← UInt64.toNat_inj]; simp
  by_cases h : o = 1 <;>
    simp [fixAction,h,gt_iff_lt,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] <;> grind

-- 1 climb, 2 intercept, 3 manual heading, 4 arc. The host provides
-- measured geometry, angle in tenths of a degree and heights in feet
-- biased by 65536 (0 means absent). The two tests for an intercept
-- distinguish a missing successor from a successor with no line.
def courseDone (kind alt target distance next line angle off lead : UInt64) : UInt64 :=
  if kind = 1 then
    (if target = 0 then (if distance > 2000 then 1 else 0)
     else if alt ≠ 0 && alt+50 ≥ target then 1 else 0)
  else if kind = 2 then
    (if next = 1 && (line ≠ 1 || angle < 150 || off ≤ 200 || off ≤ lead) then 1 else 0)
  else if kind = 4 && distance ≤ lead then 1 else 0

def CourseEnd (k a t d n g r x l : UInt64) : Prop :=
  (k = 1 ∧ ((t = 0 ∧ 2000 < d.toNat) ∨ (t ≠ 0 ∧ a ≠ 0 ∧ t.toNat ≤ a.toNat + 50))) ∨
  (k = 2 ∧ n = 1 ∧ (g ≠ 1 ∨ r.toNat < 150 ∨ x.toNat ≤ max 200 l.toNat)) ∨
  (k = 4 ∧ d.toNat ≤ l.toNat)

theorem course_done_spec (k a t d n g r x l : UInt64) (ha : a.toNat ≤ 200000) :
    courseDone k a t d n g r x l = 1 ↔ CourseEnd k a t d n g r x l := by
  have e : (a+50).toNat = a.toNat+50 := by simp [UInt64.toNat_add]; omega
  simp [courseDone, CourseEnd, ge_iff_le, gt_iff_lt, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le,e]
  grind (splits := 14)

-- Only called at the missed approach point. Preserve the lowest
-- post-crossing altitude and publish a new missed state in this frame.
def missedPoint (old past low altitude minimum : UInt64) : UInt64 × UInt64 × UInt64 :=
  have bottom := if altitude ≠ 0 && (low = 0 || altitude < low) then altitude else low
  if old = 1 then (1,0,low)
  else if past ≠ 1 then (0,0,low)
  else if altitude ≠ 0 && ((low ≠ 0 && altitude ≥ low+150) ||
      (minimum ≠ 0 && altitude > minimum+100)) then (1,0,bottom)
  else (0,1,bottom)

def Missed (o p l a m : UInt64) (y : UInt64 × UInt64 × UInt64) : Prop :=
  let go := o = 1 ∨ (p = 1 ∧ a ≠ 0 ∧ ((l ≠ 0 ∧ l.toNat+150 ≤ a.toNat) ∨
    (m ≠ 0 ∧ m.toNat+100 < a.toNat)))
  (y.1 = 1 ↔ go) ∧ (y.2.1 = 1 ↔ p = 1 ∧ ¬go) ∧
  y.2.2.toNat = (if o = 1 ∨ p ≠ 1 ∨ a = 0 then l.toNat
    else if l = 0 then a.toNat else min l.toNat a.toNat)

theorem missed_spec (o p l a m : UInt64) (hl : l.toNat ≤ 200000) (hm : m.toNat ≤ 200000) :
    Missed o p l a m (missedPoint o p l a m) := by
  have el : (l+150).toNat = l.toNat+150 := by simp [UInt64.toNat_add]; omega
  have em : (m+100).toNat = m.toNat+100 := by simp [UInt64.toNat_add]; omega
  simp only [Missed,missedPoint,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    ge_iff_le,gt_iff_lt,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,el,em]
  grind (splits := 16)

-- Hold state 0 entering, 1 outbound, 2 inbound. Lap is a saturated
-- "inbound completed" flag. Rule 0 indefinite, 1 one lap, 2 altitude.
def holdStep (state lap atStart turn crossed rule alt target : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  have outbound := state = 1 || (state = 0 && atStart = 1)
  have completed : UInt64 := if state = 2 then 1 else lap
  if outbound then (if turn = 1 then 2 else 1,lap,0)
  else if crossed ≠ 1 then (state,lap,0)
  else (1,completed,if (rule = 1 && completed = 1) ||
      (rule = 2 && alt ≠ 0 && target ≠ 0 && alt+100 ≥ target) then 1 else 0)

theorem hold_spec (s l start turn x r a t : UInt64) (ha : a.toNat ≤ 200000) :
    let y := holdStep s l start turn x r a t
    let out := s = 1 ∨ (s = 0 ∧ start = 1)
    let fix := ¬out ∧ x = 1
    y.1 = (if out then (if turn = 1 then 2 else 1) else if fix then 1 else s) ∧
    (y.2.1 = 1 ↔ l = 1 ∨ (fix ∧ s = 2)) ∧
    (y.2.2 = 1 ↔ fix ∧ ((r = 1 ∧ (l = 1 ∨ s = 2)) ∨
      (r = 2 ∧ a ≠ 0 ∧ t ≠ 0 ∧ t.toNat ≤ a.toNat+100))) := by
  have e : (a+100).toNat = a.toNat+100 := by simp [UInt64.toNat_add]; omega
  simp only [holdStep, Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,ge_iff_le,
    UInt64.le_iff_toNat_le,e]
  grind (splits := 16)

-- Missed: highest remaining floor, otherwise retain. Final: respect
-- both minimums and the current floor. Before final: an inferred
-- crossing altitude at the final fix can fill a missing constraint.
def approachTarget (missed final floor minimum highest inferred prior : UInt64) : UInt64 :=
  if missed = 1 then (if highest = 0 then prior else highest)
  else if final = 1 then (if floor > minimum then floor else minimum)
  else if floor ≠ 0 then floor else if inferred ≠ 0 then inferred else prior

theorem target_spec (m f a b r i p : UInt64) :
    let y := approachTarget m f a b r i p
    (m = 1 → y = if r = 0 then p else r) ∧
    (m ≠ 1 → f = 1 → y.toNat = max a.toNat b.toNat) ∧
    (m ≠ 1 → f ≠ 1 → y = (if a ≠ 0 then a else if i ≠ 0 then i else p)) := by
  simp [approachTarget,gt_iff_lt,UInt64.lt_iff_toNat_lt]; grind

-- Reduce a forward chain from the end. Positive step identifiers,
-- never recycled within the chain. Zero in the tail means no successor.
def resolveLeg (done id track goal next heading target : UInt64) : UInt64 × UInt64 × UInt64 :=
  if done = 1 && next ≠ 0 then (next,heading,target) else (id,track,goal)

structure LegFrame where
  id : UInt64
  track : UInt64
  goal : UInt64
  done : UInt64
  present : id ≠ 0

def LegFrame.words (f : LegFrame) := (f.id,f.track,f.goal)

-- Independent list requirement. Select the first incomplete leg,
-- falling back to the last row when the entire procedure is done.
def expectedLeg (x : LegFrame) (xs : List LegFrame) : LegFrame :=
  ((x::xs).find? (fun f => f.done != 1)).getD ((x::xs).getLast (by simp))

theorem expected_single (x : LegFrame) : expectedLeg x [] = x := by
  by_cases h : x.done = 1 <;> simp [expectedLeg, h]

theorem expected_next (x y : LegFrame) (xs : List LegFrame) :
    expectedLeg x (y::xs) = if x.done = 1 then expectedLeg y xs else x := by
  by_cases h : x.done = 1 <;> simp [expectedLeg, List.find?_cons, h]

def pickLeg (x : LegFrame) (tail : UInt64 × UInt64 × UInt64) :=
  resolveLeg x.done x.id x.track x.goal tail.1 tail.2.1 tail.2.2

theorem resolve_spec (x : LegFrame) (xs : List LegFrame) :
    (x::xs).foldr pickLeg (0,0,0) = (expectedLeg x xs).words := by
  induction xs generalizing x with
  | nil => simp [pickLeg,resolveLeg,expected_single,LegFrame.words]
  | cons y ys ih =>
    rw [List.foldr_cons, ih, expected_next]
    by_cases h : x.done = 1 <;>
      simp [pickLeg,resolveLeg,LegFrame.words,h,(expectedLeg y ys).present]

end Horizon
