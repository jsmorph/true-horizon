module
public import Std
@[expose] public section
namespace Horizon

-- Positive ordinals, zero inactive or missing. Commands are tick (0),
-- start (1), stop (2), explicit go-around (3), vectors back to final (4).
-- Return the cursor, missed mode and whether to reset leg-local history.
def activate (op id n requested first missed : UInt64) : UInt64 × UInt64 × UInt64 :=
  let start := if requested = 0 || requested > n then 1 else requested
  if op = 2 || n = 0 then (0,0,1)
  else if op = 1 then (start,if first ≠ 0 && first ≤ start then 1 else 0,1)
  else if id = 0 || id > n then (0,0,0)
  else if op = 3 && first ≠ 0 && first ≤ n then (first,1,1)
  else if op = 4 && requested ≠ 0 && requested ≤ n && (first = 0 || requested < first)
    then (requested,0,1)
  else (id,missed,0)

abbrev Cursor := UInt64 × UInt64 × UInt64

def Activation (op id n request b m : UInt64) (t : Cursor) : Prop :=
  let pick := if 1 ≤ request.toNat ∧ request.toNat ≤ n.toNat then request else 1
  let live := 0 < id.toNat ∧ id.toNat ≤ n.toNat
  let go := op = 3 ∧ 1 ≤ b.toNat ∧ b.toNat ≤ n.toNat
  let join := op = 4 ∧ 1 ≤ request.toNat ∧ request.toNat ≤ n.toNat ∧ (b = 0 ∨ request < b)
  (op = 2 ∨ n = 0 → t = (0,0,1)) ∧
  (op ≠ 2 → n ≠ 0 →
    (op = 1 → t = (pick,if b ≠ 0 ∧ b ≤ pick then 1 else 0,1)) ∧
    (op ≠ 1 → (¬ live → t = (0,0,0)) ∧ (live →
      (go → t = (b,1,1)) ∧ (join → t = (request,0,1)) ∧
      (¬go → ¬join → t = (id,m,0))))) ∧ t.1.toNat ≤ n.toNat

set_option maxHeartbeats 1500000 in
theorem activate_spec (op i n p b m : UInt64) : Activation op i n p b m (activate op i n p b m) := by
  have z (x : UInt64) : x = 0 ↔ x.toNat = 0 := by rw [← UInt64.toNat_inj]; simp
  simp only [Activation,activate,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    gt_iff_lt,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,z]
  grind (splits := 40)

-- Determine one transition. Do not fall through into a missed segment.
-- A coded missed entry jumps forward. An uncoded go-around latches
-- missed mode here. End-of-missed stays latched until the next entry.
def moveLeg (id n first missed ended action go : UInt64) : UInt64 × UInt64 × UInt64 :=
  let next := id+1
  if ended = 1 then (id,missed,1)
  else if go = 1 then
    if id < first && first ≤ n then (first,1,0) else (id,1,0)
  else if action = 1 && id < n && (missed = 1 || first = 0 || next < first) then (next,missed,0)
  else (id,missed,if missed = 1 && action = 1 && id = n then 1 else 0)

-- Independent transition relation. Staying at a completed non-missed
-- boundary does not grant permission to enter the missed segment.
def Moves (i n b m e a g : UInt64) (t : Cursor) : Prop :=
  let jump := i.toNat < b.toNat ∧ b.toNat ≤ n.toNat
  let ordinary := a = 1 ∧ i.toNat < n.toNat ∧
    (m = 1 ∨ b = 0 ∨ i.toNat+1 < b.toNat)
  (e = 1 → t = (i,m,1)) ∧
  (e ≠ 1 → g = 1 → t = (if jump then b else i,1,0)) ∧
  (e ≠ 1 → g ≠ 1 →
    (t.1.toNat = i.toNat + (if ordinary then 1 else 0)) ∧
    t.2.1 = m ∧ (t.2.2 = 1 ↔ m = 1 ∧ a = 1 ∧ i = n)) ∧
  i.toNat ≤ t.1.toNat ∧ t.1.toNat ≤ n.toNat ∧
  (t.1 ≠ i → t.2.2 = 0) ∧ (m = 1 → t.2.1 = 1)

set_option maxHeartbeats 1500000 in
theorem move_spec (i n b m e a g : UInt64) (hi : i.toNat ≤ n.toNat) (hn : n.toNat ≤ 64) :
    Moves i n b m e a g (moveLeg i n b m e a g) := by
  have inc : (i+1).toNat = i.toNat+1 := by simp [UInt64.toNat_add]; omega
  have eq : i = n ↔ i.toNat = n.toNat := by rw [← UInt64.toNat_inj]
  simp only [moveLeg,Moves,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,inc,eq]
  grind (splits := 28)

-- Entry clears hold phase, lap flag, and the post-crossing low together.
def legMemory (reset phase lap low : UInt64) : UInt64 × UInt64 × UInt64 :=
  if reset = 1 then (0,0,0) else (phase,lap,low)

theorem memory_spec (r p l a : UInt64) :
    (r = 1 → legMemory r p l a = (0,0,0)) ∧
    (r ≠ 1 → legMemory r p l a = (p,l,a)) := by simp [legMemory]; grind

-- PT 19, HA 20, HF 21, HM 22 in ApproachPack.h.
def holdRule (term missed : UInt64) : UInt64 :=
  if term = 20 then 2
  else if term = 19 || term = 21 || (term = 22 && missed ≠ 1) then 1 else 0

theorem hold_rule_spec (t m : UInt64) :
    (holdRule t m = 2 ↔ t = 20) ∧
    (holdRule t m = 1 ↔ t = 19 ∨ t = 21 ∨ (t = 22 ∧ m ≠ 1)) ∧
    (t = 22 → m = 1 → holdRule t m = 0) := by
  simp [holdRule]; grind

end Horizon
