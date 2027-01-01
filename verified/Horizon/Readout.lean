module
public import Std
@[expose] public section
namespace Horizon

-- Missing altitude word zero, else whole feet biased by 65536.
def higherFloor (now tail : UInt64) : UInt64 := if now < tail then tail else now

def GreatestFloor (xs : List UInt64) (z : UInt64) : Prop :=
  (∀ x ∈ xs, x.toNat ≤ z.toNat) ∧ (z = 0 ∨ z ∈ xs) ∧
  (z = 0 ↔ ∀ x ∈ xs, x = 0)

theorem suffix_spec (xs : List UInt64) : GreatestFloor xs (xs.foldr higherFloor 0) := by
  induction xs with
  | nil => simp [GreatestFloor]
  | cons x xs ih =>
    let y := xs.foldr higherFloor 0
    change GreatestFloor xs y at ih
    change GreatestFloor (x::xs) (higherFloor x y)
    obtain ⟨bound,present,zero⟩ := ih
    have z (a : UInt64) : a = 0 ↔ a.toNat = 0 := by rw [← UInt64.toNat_inj]; simp
    simp only [GreatestFloor,higherFloor,List.forall_mem_cons,UInt64.lt_iff_toNat_lt]
    simp only [List.mem_cons]
    split
    · rename_i h
      have hn : y ≠ 0 := by intro h0; have := (z y).mp h0; omega
      exact ⟨⟨by omega,bound⟩,Or.inr (Or.inr (present.resolve_left hn)),by grind⟩
    · rename_i h
      refine ⟨⟨by omega,fun w hw => Nat.le_trans (bound w hw) (by omega)⟩,by simp,?_⟩
      rw [← zero,z,z]; omega

-- Determine final, past-MAP and holding flags from the resulting
-- mode, ordinal and phase. These outputs are from a single instant.
def modeFlags (id faf map missed action phase : UInt64) : UInt64 × UInt64 × UInt64 :=
  (if missed ≠ 1 && faf ≠ 0 && faf < id && id ≤ map then 1 else 0,
   if missed ≠ 1 && action = 3 then 1 else 0,
   if phase = 0 then 0 else 1)

def FlagsModel (i f b m a p : UInt64) (z : UInt64 × UInt64 × UInt64) : Prop :=
  (z.1 = 1 ↔ m ≠ 1 ∧ f ≠ 0 ∧ f.toNat < i.toNat ∧ i.toNat ≤ b.toNat) ∧
  (z.2.1 = 1 ↔ m ≠ 1 ∧ a = 3) ∧ (z.2.2 = 1 ↔ p ≠ 0) ∧
  (m = 1 → z.1 = 0 ∧ z.2.1 = 0)

theorem flags_spec (i f b m a p : UInt64) : FlagsModel i f b m a p (modeFlags i f b m a p) := by
  simp [modeFlags,FlagsModel,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le]
  grind

-- Only the inbound procedure turn can inherit its successor's
-- constraint. A missing floor on the successor does not erase one.
def turnFloor (kind term phase floor following : UInt64) : UInt64 :=
  if kind = 5 && term = 19 && phase = 2 && following ≠ 0 then following else floor

theorem turn_floor_spec (k t p x y : UInt64) :
    turnFloor k t p x y = if k = 5 ∧ t = 19 ∧ p = 2 ∧ y ≠ 0 then y else x := by
  simp [turnFloor,and_assoc]

-- Select direct bearing while recovering or entering a hold.
-- A change to outbound or inbound is visible in the same frame.
def steering (kind phase action course direct inbound outbound : UInt64) : UInt64 :=
  if kind = 5 then
    if phase = 1 then outbound else if phase = 2 then inbound else direct
  else if action = 2 then direct else course

theorem steering_spec (k p a c d i o : UInt64) :
    let t := steering k p a c d i o
    (k = 5 → (p = 0 → t = d) ∧ (p = 1 → t = o) ∧ (p = 2 → t = i)) ∧
    (k ≠ 5 → t = if a = 2 then d else c) := by
  simp [steering]; grind

end Horizon
