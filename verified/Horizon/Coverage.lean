module
public import Horizon.Paths
@[expose] public section
namespace Horizon

-- State and cursor for increasing, possibly overlapping half-open intervals.
-- Reporting 1 at the end also requires reaching the requested positive extent.
def cover (state cursor first last known lower upper required : UInt64) : UInt64 × UInt64 :=
  let prior := if state = 1 && first > cursor then 0 else state
  (corridor prior known lower upper required, if cursor < last then last else cursor)

def finishCover (state cursor extent : UInt64) : UInt64 :=
  if state = 2 then 2 else if state = 1 && extent > 0 && extent ≤ cursor then 1 else 0

structure Tile where
  first : UInt64
  last : UInt64
  sample : Sample

def Tile.protects (x : Tile) (p : Nat) : Prop :=
  x.first.toNat ≤ p ∧ p < x.last.toNat ∧ x.sample.known = 1 ∧
  x.sample.upper.toNat + x.sample.required.toNat ≤ x.sample.lower.toNat

def coverStep (z : UInt64 × UInt64) (x : Tile) :=
  cover z.1 z.2 x.first x.last x.sample.known x.sample.lower x.sample.upper x.sample.required

theorem cover_spec (s c f l k a b r : UInt64) :
    let z := cover s c f l k a b r
    (z.1 = 1 ↔ s = 1 ∧ f ≤ c ∧ k = 1 ∧ b.toNat + r.toNat ≤ a.toNat) ∧
    (z.1 = 2 ↔ s = 2 ∨ (k = 1 ∧ a.toNat < b.toNat + r.toNat)) ∧
    z.2.toNat = max c.toNat l.toNat := by
  simp only [cover, (corridor_spec ..).1, (corridor_spec ..).2, Bool.and_eq_true,
    decide_eq_true_eq, gt_iff_lt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
    apply_ite UInt64.toNat]
  grind

theorem cover_prefix (xs : List Tile) (s c : UInt64) :
    let out := xs.foldl coverStep (s,c)
    out.1 = 1 → s = 1 ∧ ∀ p : Nat, c.toNat ≤ p → p < out.2.toNat →
      ∃ x ∈ xs, x.protects p := by
  induction xs generalizing s c with
  | nil => simp
  | cons x xs ih =>
    let z := coverStep (s,c) x
    have rule : (z.1 = 1 ↔ s = 1 ∧ x.first ≤ c ∧ x.sample.known = 1 ∧
        x.sample.upper.toNat + x.sample.required.toNat ≤ x.sample.lower.toNat) ∧
        z.2.toNat = max c.toNat x.last.toNat :=
      ⟨(cover_spec ..).1, (cover_spec ..).2.2⟩
    intro out good
    obtain ⟨first,rest⟩ := ih z.1 z.2 good
    obtain ⟨hs,hf,hk,hc⟩ := rule.1.mp first
    refine ⟨hs, ?_⟩
    intro p hp hi
    by_cases e : p < x.last.toNat
    · exact ⟨x, List.mem_cons_self, Nat.le_trans (UInt64.le_iff_toNat_le.mp hf) hp, e, hk, hc⟩
    · obtain ⟨y,hy,ok⟩ := rest p (by rw [rule.2]; omega) hi
      exact ⟨y, List.mem_cons_of_mem _ hy, ok⟩

-- A missing interval cannot produce a clear result, even if every supplied
-- tile independently has enough clearance.
theorem coverage (xs : List Tile) (extent : UInt64) :
    let z := xs.foldl coverStep (1,0)
    finishCover z.1 z.2 extent = 1 →
      0 < extent.toNat ∧ ∀ p : Nat, p < extent.toNat → ∃ x ∈ xs, x.protects p := by
  intro z h
  have ok : z.1 = 1 ∧ 0 < extent.toNat ∧ extent.toNat ≤ z.2.toNat := by
    simp [finishCover, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at h
    grind
  exact ⟨ok.2.1, fun p hp => ((cover_prefix xs 1 0) ok.1).2 p (Nat.zero_le _)
    (Nat.lt_of_lt_of_le hp ok.2.2)⟩

end Horizon
