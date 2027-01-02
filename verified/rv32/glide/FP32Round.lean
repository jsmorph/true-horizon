import rv32.glide.FP32Grid
namespace GlideRV.Bridge.Glue.Flow.FP32
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
def bracket (n d : Nat) : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | fuel+1,l,h =>
    let m := (l+h)/2
    if grid d m ≤ n then bracket n d fuel m h else bracket n d fuel l m

theorem bracketed {n d l h fuel : Nat} (positive : 0 < d) (lo : grid d l ≤ n) (hi : n < grid d h)
    (width : h ≤ l + 2^fuel) :
    let i := bracket n d fuel l h
    l ≤ i ∧ i < h ∧ grid d i ≤ n ∧ n < grid d (i+1) := by
  have ord : l < h := by
    rcases Nat.lt_trichotomy l h with e|e|e
    · exact e
    · subst h;omega
    · have lt := grid_lt positive e;omega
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

def error (n d k : Nat) := n - grid d k + (grid d k - n)

def best (n d i : Nat) :=
  if error n d i < error n d (i+1) ∨ (error n d i = error n d (i+1) ∧ i%2 = 0)
    then i else i+1

theorem neighbors {n d i : Nat} (positive : 0 < d) (lo : grid d i ≤ n) (hi : n < grid d (i+1)) (k : Nat) :
    error n d (best n d i) ≤ error n d k ∧
    (error n d (best n d i) = error n d k → best n d i ≠ k → best n d i % 2 = 0) := by
  unfold best
  split
  · rcases Nat.lt_trichotomy k i with h|h|h
    · have lt := grid_lt positive h;unfold error at *;omega
    · subst k;exact ⟨Nat.le_refl _,fun _ ne => False.elim (ne rfl)⟩
    · rcases Nat.eq_or_lt_of_le (show i+1 ≤ k by omega) with eq|gt
      · subst k;omega
      · have lt := grid_lt positive gt;unfold error at *;omega
  · rcases Nat.lt_trichotomy k (i+1) with h|h|h
    · rcases Nat.eq_or_lt_of_le (show k ≤ i by omega) with eq|lt
      · subst k;omega
      · have cmp := grid_lt positive lt;unfold error at *;omega
    · subst k;exact ⟨Nat.le_refl _,fun _ ne => False.elim (ne rfl)⟩
    · have lt := grid_lt positive h;unfold error at *;omega

-- Compare with the virtual next value too. Selecting it produces
-- infinity. This handles the exact half-ulp overflow tie.
def nearest (n d : Nat) :=
  if n < grid d capacity then best n d (bracket n d 31 0 capacity) else capacity

def Rounded (n d k : Nat) : Prop :=
  k ≤ capacity ∧ ∀ j, j ≤ capacity →
    error n d k ≤ error n d j ∧
    (error n d k = error n d j → k ≠ j → k % 2 = 0)

theorem optimal (n d : Nat) (positive : 0 < d) : Rounded n d (nearest n d) := by
  unfold nearest Rounded
  have pos : 0 < capacity := by decide +kernel
  split
  · rename_i small
    obtain ⟨_,bound,lo,hi⟩ := bracketed (d:=d) (l:=0) (fuel:=31) positive
      (by simp [grid,units]) small (by decide +kernel)
    refine ⟨?_,fun j _ => neighbors positive lo hi j⟩
    unfold best
    split <;> omega
  · rename_i big
    refine ⟨Nat.le_refl _,fun j hj => ?_⟩
    by_cases eq : j = capacity
    · subst j
      exact ⟨Nat.le_refl _,fun _ ne => False.elim (ne rfl)⟩
    · have lt := grid_lt positive (show j < capacity by omega)
      unfold error
      omega

end GlideRV.Bridge.Glue.Flow.FP32
