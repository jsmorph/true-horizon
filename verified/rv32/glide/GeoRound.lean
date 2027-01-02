import rv32.glide.GeoMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

-- Binary search over adjacent nonnegative encodings. The exclusive upper
-- sentinel capacity has the mathematical spacing of the next exponent.
def bracket (n : Nat) : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | fuel+1,l,h =>
    let m := (l+h)/2
    if units m ≤ n then bracket n fuel m h else bracket n fuel l m

theorem bracketed {n l h fuel : Nat} (lo : units l ≤ n) (hi : n < units h)
    (width : h ≤ l + 2^fuel) :
    let i := bracket n fuel l h
    l ≤ i ∧ i < h ∧ units i ≤ n ∧ n < units (i+1) := by
  have ord : l < h := by
    rcases Nat.lt_trichotomy l h with e|e|e
    · exact e
    · subst h;omega
    · have lt := units_lt e;omega
  induction fuel generalizing l h with
  | zero =>
    have eq : h = l+1 := by simp only [Nat.pow_zero] at width;omega
    subst h
    exact ⟨Nat.le_refl _,ord,lo,hi⟩
  | succ k ih =>
    rw [Nat.pow_succ] at width
    simp only [bracket]
    split
    · rename_i cmp
      obtain ⟨a,b,c,d⟩ := ih cmp hi (by omega) (by omega)
      exact ⟨by omega,b,c,d⟩
    · rename_i cmp
      have more : l < (l+h)/2 := by
        by_cases eq : l = (l+h)/2
        · rw [←eq] at cmp;contradiction
        · omega
      obtain ⟨a,b,c,d⟩ := ih lo (Nat.lt_of_not_le cmp) (by omega) more
      exact ⟨a,by omega,c,d⟩

def best (n i : Nat) :=
  if error n i < error n (i+1) ∨ (error n i = error n (i+1) ∧ i%2 = 0)
    then i else i+1

theorem neighbors {n i : Nat} (lo : units i ≤ n) (hi : n < units (i+1)) (k : Nat) :
    error n (best n i) ≤ error n k ∧
    (error n (best n i) = error n k → best n i ≠ k → best n i % 2 = 0) := by
  unfold best
  split
  · rcases Nat.lt_trichotomy k i with h|h|h
    · have lt := units_lt h;unfold error at *;omega
    · subst k;exact ⟨Nat.le_refl _,fun _ ne => False.elim (ne rfl)⟩
    · rcases Nat.eq_or_lt_of_le (show i+1 ≤ k by omega) with eq|gt
      · subst k;omega
      · have lt := units_lt gt;unfold error at *;omega
  · rcases Nat.lt_trichotomy k (i+1) with h|h|h
    · rcases Nat.eq_or_lt_of_le (show k ≤ i by omega) with eq|lt
      · subst k;omega
      · have cmp := units_lt lt;unfold error at *;omega
    · subst k;exact ⟨Nat.le_refl _,fun _ ne => False.elim (ne rfl)⟩
    · have lt := units_lt h;unfold error at *;omega

def nearest (n : Nat) : Nat :=
  if n < units capacity then best n (bracket n 63 0 capacity) else capacity

theorem optimal (n : Nat) :
    nearest n ≤ capacity ∧
    (capacity ≤ nearest n → units (capacity-1) < n) ∧
    (nearest n < capacity → ∀ k, k < capacity →
      error n (nearest n) ≤ error n k ∧
      (error n (nearest n) = error n k → nearest n ≠ k → nearest n % 2 = 0)) := by
  unfold nearest
  have pos : 0 < capacity := by decide +kernel
  split
  · rename_i small
    obtain ⟨_,bound,lo,hi⟩ := bracketed (l:=0) (fuel:=63) (by exact Nat.zero_le n)
      small (by decide +kernel)
    refine ⟨?_,?_,fun _ k _ => neighbors lo hi k⟩
    · unfold best;split <;> omega
    · unfold best
      split
      · omega
      · intro gt
        have eq : capacity-1 = bracket n 63 0 capacity := by omega
        rw [eq]
        have larger := units_lt (Nat.lt_succ_self (bracket n 63 0 capacity))
        unfold error at *
        omega
  · have cmp := units_lt (show capacity-1 < capacity by omega)
    exact ⟨Nat.le_refl _,fun _ => by omega,fun ne => False.elim (by omega)⟩

end GlideRV.Bridge.Glue.Flow.Geo
