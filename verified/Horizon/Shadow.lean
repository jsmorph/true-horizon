module
public import Horizon.Glide

@[expose] public section
namespace Horizon.Shadow

-- A finite margin in feet is represented here as a rational. Floating-point
-- classification and conversion in the host are separate implementation obligations.
structure Candidate where
  airport : Fin 65535
  feet : Int
  denominator : Int
  positive : 0 < denominator
  bounded : -1048576 ≤ (feet * 16) / denominator ∧ (feet * 16) / denominator ≤ 1048576
  surface : Fin 3
  length : Fin 4

def key (a : Option (Fin 65535)) : UInt64 :=
  match a with
  | none => 0
  | some i => UInt64.ofNat (i.val + 1)

theorem key_injective (a b : Option (Fin 65535)) : key a = key b ↔ a = b := by
  cases a <;> cases b <;> simp [key, ← UInt64.toNat_inj, Fin.ext_iff] <;> omega

def encode (x : Candidate) : Field :=
  ⟨key (some x.airport), UInt64.ofNat (1048576 + x.feet * 16 / x.denominator).toNat,
    UInt64.ofNat x.surface.val, UInt64.ofNat x.length.val⟩

theorem admitted (x : Candidate) (ex : Option (Fin 65535)) :
    (encode x).admitted (key ex) ↔ some x.airport ≠ ex := by
  change (key (some x.airport) ≠ key none ∧ key (some x.airport) ≠ key ex) ↔ _
  simp [Ne, key_injective]

theorem sign (x : Candidate) : (encode x).reaches ↔ 0 ≤ x.feet := by
  have hb := x.bounded
  have h : 0 ≤ x.feet * 16 / x.denominator ↔ 0 ≤ x.feet * 16 :=
    Int.ediv_nonneg_iff_of_pos x.positive
  simp [Field.reaches, encode]
  omega

-- None denotes an unavailable slot. Keep the actual slot index in the conclusion.
abbrev Slots := List (Option Candidate)
def rows (xs : Slots) := xs.filterMap (Option.map encode)

theorem member (xs : Slots) (f : Field) :
    f ∈ rows xs ↔ ∃ (i : Nat) (x : Candidate), xs[i]? = some (some x) ∧ encode x = f := by
  rw [rows, List.mem_filterMap]
  constructor
  · rintro ⟨_ | x, hx, h⟩
    · cases h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    exact ⟨i, x, hi, Option.some.inj h⟩
  · rintro ⟨i, x, hi, rfl⟩
    exact ⟨some x, List.mem_iff_getElem?.mpr ⟨i, hi⟩, rfl⟩

def incumbent (xs : Slots) (inc ex : UInt64) : Field :=
  ((rows xs).find? fun f => decide (f.id = inc ∧ f.id ≠ 0 ∧ f.id ≠ ex)).getD emptyField

theorem current (xs : Slots) (inc ex : UInt64) :
    let old := incumbent xs inc ex
    old.id = 0 ∨ (old ∈ rows xs ∧ old.admitted ex) := by
  unfold incumbent
  cases h : (rows xs).find? (fun f => decide (f.id = inc ∧ f.id ≠ 0 ∧ f.id ≠ ex)) with
  | none => exact Or.inl rfl
  | some f =>
    have eligible := List.find?_some h
    simp only [decide_eq_true_eq] at eligible
    exact Or.inr ⟨List.mem_of_find?_eq_some h, eligible.2⟩

-- Resuming a fresh history adds the modular tick difference to the extended
-- clock. The host starts a new history for gaps of at least five seconds.
theorem extend_clock (time : UInt64) (before tick : UInt32) (dt : Nat)
    (lo : before.toNat = time.toNat % 4294967296)
    (hi : tick.toNat = (time.toNat + dt) % 4294967296)
    (fresh : dt < 5000) (fits : time.toNat + dt < 2^64) :
    (tick - before).toNat = dt ∧
    (time + (tick - before).toUInt64).toNat = time.toNat + dt := by
  have diff : (tick - before).toNat = dt := by
    rw [UInt32.toNat_sub, lo, hi]
    omega
  exact ⟨diff, by rw [UInt64.toNat_add, UInt32.toNat_toUInt64, diff, Nat.mod_eq_of_lt fits]⟩

end Horizon.Shadow
