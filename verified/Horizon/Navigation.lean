module
public import Std
@[expose] public section
namespace Horizon

-- Distances in hundredths of a nautical mile. Clamp past-the-fix values
-- to zero. Keep "no usable geometry" separate from "at the fix".
def sequenceLeg (active valid index count along lead : UInt64) : UInt64 :=
  if active = 1 && valid = 1 && index < count then
    if count - index > 1 && along ≤ (if lead < 15 then 15 else if lead > 200 then 200 else lead)
    then 1 else 0
  else 0

theorem sequence_spec (a g i n x l : UInt64) :
    sequenceLeg a g i n x l = 1 ↔
      a = 1 ∧ g = 1 ∧ i.toNat + 1 < n.toNat ∧
      x.toNat ≤ 200 ∧ (x.toNat ≤ 15 ∨ x.toNat ≤ l.toNat) := by
  by_cases h : i < n
  · have hi : i ≤ n := by rw [UInt64.lt_iff_toNat_lt] at h; rw [UInt64.le_iff_toNat_le]; omega
    have eq := UInt64.toNat_sub_of_le n i hi
    rw [UInt64.lt_iff_toNat_lt] at h
    simp [sequenceLeg, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
      apply_ite UInt64.toNat, eq, h]
    grind
  · simp [sequenceLeg, h]
    rw [UInt64.lt_iff_toNat_lt] at h
    omega

-- ARINC constraint letter as ASCII, altitudes biased by 65536 ft. 0 absent.
def fixFloor (kind first second : UInt64) : UInt64 :=
  if first = 0 then 0 else if second = 0 then first else
    if kind = 66 then (if first < second then first else second)
    else if kind = 74 || kind = 72 || kind = 73 then second else first

theorem floor_spec (k a b : UInt64) :
    let v := fixFloor k a b
    (v = 0 ↔ a = 0) ∧ (b = 0 → v = a) ∧
    (k = 66 → b ≠ 0 → v.toNat = min a.toNat b.toNat) ∧
    (a ≠ 0 → b ≠ 0 → k = 74 ∨ k = 72 ∨ k = 73 → v = b) ∧
    (k ≠ 66 → k ≠ 74 → k ≠ 72 → k ≠ 73 → v = a) := by
  simp [fixFloor, UInt64.lt_iff_toNat_lt, apply_ite UInt64.toNat]
  grind

-- The host supplies the first usable row ID of each class for this category.
-- 0 means no matching row. A decision altitude requires a vertical path.
def minimums (category path da straight circle : UInt64) : UInt64 :=
  if category > 3 then 0 else if path = 1 && da ≠ 0 then da
  else if straight ≠ 0 then straight else circle

theorem minimums_spec (c p a s t : UInt64) :
    let r := minimums c p a s t
    (r ≠ 0 ↔ c.toNat < 4 ∧ ((p = 1 ∧ a ≠ 0) ∨ s ≠ 0 ∨ t ≠ 0)) ∧
    (c.toNat < 4 → p = 1 → a ≠ 0 → r = a) ∧
    (c.toNat < 4 → p ≠ 1 ∨ a = 0 → r = if s = 0 then t else s) := by
  simp [minimums, gt_iff_lt, UInt64.lt_iff_toNat_lt]
  grind

-- On one clipped horizontal passage, the altitude is linear between
-- endpoint heights. The airspace has fixed inclusive limits on this piece.
-- 0 unknown, 1 separated, 2 intersection (including contact).
def passage (known entry exit floor ceiling : UInt64) : UInt64 :=
  if known = 1 && floor ≤ ceiling then
    if entry < floor && exit < floor then 1 else
    if entry > ceiling && exit > ceiling then 1 else 2
  else 0

theorem passage_spec (k a b lo hi : UInt64) :
    let out := passage k a b lo hi
    let hit := ∃ h : Nat, lo.toNat ≤ h ∧ h ≤ hi.toNat ∧
      min a.toNat b.toNat ≤ h ∧ h ≤ max a.toNat b.toNat
    (out = 0 ↔ k ≠ 1 ∨ hi < lo) ∧
    (out = 2 ↔ k = 1 ∧ hit) ∧
    (out = 1 ↔ k = 1 ∧ lo ≤ hi ∧ ¬hit) := by
  have meet : (∃ h : Nat, lo.toNat ≤ h ∧ h ≤ hi.toNat ∧
        min a.toNat b.toNat ≤ h ∧ h ≤ max a.toNat b.toNat) ↔
      lo.toNat ≤ hi.toNat ∧ lo.toNat ≤ max a.toNat b.toNat ∧ min a.toNat b.toNat ≤ hi.toNat := by
    constructor
    · rintro ⟨_,_,_,_,_⟩; omega
    · intro h; exact ⟨max lo.toNat (min a.toNat b.toNat), by omega⟩
  simp [passage, meet, gt_iff_lt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  by_cases hk : k = 1 <;> simp [hk]
  split <;> (try split) <;> (try split) <;> simp <;> omega

end Horizon
