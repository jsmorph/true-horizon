module
public import Std
@[expose] public section
namespace Horizon

-- Take the last eligible pair through the missed point. The candidate
-- is its destination ordinal. An ineligible pair leaves the prior choice.
def chooseJoin (prev candidate straight ahead : UInt64) : UInt64 :=
  if straight = 1 && ahead = 1 then candidate else prev

structure JoinPair where
  id : UInt64
  straight : UInt64
  ahead : UInt64

def eligible (p : JoinPair) := p.straight == 1 && p.ahead == 1

def bestJoin (first : UInt64) (xs : List JoinPair) : UInt64 :=
  ((xs.reverse.find? eligible).map JoinPair.id).getD first

theorem join_choice (first : UInt64) (xs : List JoinPair) :
    xs.foldl (fun z p => chooseJoin z p.id p.straight p.ahead) first = bestJoin first xs := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp only [bestJoin,List.reverse_cons,List.find?_append]
    cases xs.reverse.find? eligible <;> simp [eligible,chooseJoin] <;> grind

-- Work from the immutable original final fix on every vector command.
-- Zero means no insertion, 1 JOIN, 2 right BASE, 3 left BASE.
def joinKind (first choice count course range angle circuit cross : UInt64) : UInt64 :=
  if first ≤ 1 || choice ≠ first || count ≥ 64 || course ≥ 360000 then 0
  else if range ≥ 500000 && angle ≤ 45000 then 0
  else if circuit ≠ 1 then 1 else if cross ≥ 400000000000000 then 2 else 3

def JoinKindModel (f c n a d t b x z : UInt64) : Prop :=
  let needed := 1 < f.toNat ∧ c = f ∧ n.toNat < 64 ∧ a.toNat < 360000 ∧
    (d.toNat < 500000 ∨ 45000 < t.toNat)
  (z = 0 ↔ ¬needed) ∧ (z = 1 ↔ needed ∧ b ≠ 1) ∧
  (z = 2 ↔ needed ∧ b = 1 ∧ 400000000000000 ≤ x.toNat) ∧
  (z = 3 ↔ needed ∧ b = 1 ∧ x.toNat < 400000000000000)

theorem join_kind_spec (f c n a d t b x : UInt64) :
    JoinKindModel f c n a d t b x (joinKind f c n a d t b x) := by
  simp only [joinKind,JoinKindModel,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    ge_iff_le,UInt64.le_iff_toNat_le,UInt64.reduceToNat]
  grind

-- Relative to the final fix, micro-NM biased by 4 NM. Heading
-- components in signed ppm with bias 1000000, east then north.
def joinOffset (kind east north : UInt64) : UInt64 × UInt64 :=
  if kind = 1 then (8000000-4*east,8000000-4*north)
  else if kind = 2 then (4000000+north-east,6000000-north-east)
  else if kind = 3 then (6000000-east-north,4000000+east-north)
  else (4000000,4000000)

def JoinOffsetModel (k e n : UInt64) (z : UInt64 × UInt64) : Prop :=
  let u := (e.toNat : Int)-1000000
  let v := (n.toNat : Int)-1000000
  let x := (z.1.toNat : Int)-4000000
  let y := (z.2.toNat : Int)-4000000
  (k = 1 → x = -4*u ∧ y = -4*v) ∧ (k = 2 → x = v-u ∧ y = -v-u) ∧
  (k = 3 → x = -u-v ∧ y = u-v) ∧ (k = 0 → x = 0 ∧ y = 0) ∧
  z.1.toNat ≤ 8000000 ∧ z.2.toNat ≤ 8000000

theorem join_offset_spec (k e n : UInt64) (he : e.toNat ≤ 2000000) (hn : n.toNat ≤ 2000000) :
    JoinOffsetModel k e n (joinOffset k e n) := by
  by_cases a : k = 1
  · subst k; simp [joinOffset,JoinOffsetModel,UInt64.toNat_sub,UInt64.toNat_mul] <;> omega
  by_cases b : k = 2
  · subst k; simp [joinOffset,JoinOffsetModel,UInt64.toNat_sub,UInt64.toNat_add] <;> omega
  by_cases c : k = 3
  · subst k; simp [joinOffset,JoinOffsetModel,UInt64.toNat_sub,UInt64.toNat_add] <;> omega
  simp [joinOffset,JoinOffsetModel,a,b,c]

def shiftFix (before old : UInt64) : UInt64 :=
  if before ≠ 0 && before ≤ old then old+1 else old

theorem shift_spec (p i : UInt64) (hi : i.toNat ≤ 63) :
    (shiftFix p i).toNat = i.toNat + (if 0 < p.toNat ∧ p.toNat ≤ i.toNat then 1 else 0) ∧
    (shiftFix p i).toNat ≤ 64 := by
  have z : p ≠ 0 ↔ 0 < p.toNat := by simp [← UInt64.toNat_inj]; omega
  have inc : (i+1).toNat = i.toNat+1 := by simp [UInt64.toNat_add]; omega
  simp only [shiftFix,Bool.and_eq_true,decide_eq_true_eq,z,UInt64.le_iff_toNat_le]
  split <;> simp [inc] <;> omega

end Horizon
