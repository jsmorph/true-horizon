import rv32.glide.Panel
namespace GlideRV
open GlideRV.Stream
set_option maxHeartbeats 2500000

-- The ceiling of the greatest decoded vertex also dominates every
-- convex combination of the four heights (including bilinear sampling).
-- Compare in biased metre codes so the weights can be natural numbers.
def weightedHeight (x : W) (weight : Nat) := (x.toNat/2*2)*weight

theorem cell_envelope {r y} (call : Called pc_peak app_peak peak r y)
    (valid : ∀ x ∈ codes r, x ≤ 65536) (known : y.1 ≠ 20000001) (a b c d : Nat) :
    weightedHeight (r 10) a + weightedHeight (r 11) b +
    weightedHeight (r 12) c + weightedHeight (r 13) d ≤ y.2.toNat*(a+b+c+d) := by
  have hi : summit r ≤ 65536 := by
    simp only [codes,List.forall_mem_cons] at valid;unfold summit;omega
  have eq := (post peak_file.2.2 call hi).1
  have ok := (peak_image call valid).1
  have live : summit r < 65536 := by
    have bad := mt ok.mpr known
    simp [codes] at bad
    unfold summit at hi ⊢
    omega
  have one (w : W) (n : Nat) (h : w.toNat ≤ summit r) :
      weightedHeight w n ≤ y.2.toNat*n := by
    rw [weightedHeight,eq]
    apply Nat.mul_le_mul_right;omega
  simp only [Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (one _ _ (by unfold summit;omega)) (one _ _ (by unfold summit;omega)))
    (one _ _ (by unfold summit;omega))) (one _ _ (by unfold summit;omega))

-- Any point earlier than a sampled point with a certified upper bound
-- on intervening ground. All heights and distances share denominator k.
-- This premise must be checked independently for the whole interval.
theorem interval_clearance (a g d v r k A G D V R : Nat)
    (sample : 20*g+2*(d*v)+min (min d 2000*r) 600000 ≤ 20*a)
    (height : a*k ≤ A) (ground : G ≤ g*k)
    (before : D ≤ d*k) (speed : V ≤ v*k) (reserve : R ≤ r*k) :
    20*(G*k) + 2*(D*V) + min (min D (2000*k)*R) (600000*(k*k)) ≤ 20*(A*k) := by
  have loss := Nat.mul_le_mul before speed
  have limit : min D (2000*k) ≤ min d 2000*k := by
    rcases Nat.le_total d 2000 with l|h
    · rw [Nat.min_eq_left l];omega
    · rw [Nat.min_eq_right h];omega
  have want := Nat.mul_le_mul limit reserve
  have rearrange (x y : Nat) : x*k*(y*k) = x*y*(k*k) := by ac_rfl
  rw [rearrange] at loss want
  have used := Nat.mul_le_mul_right (k*k) sample
  have gg := Nat.mul_le_mul_right k ground
  have aa := Nat.mul_le_mul_right k height
  rw [Nat.mul_assoc] at aa
  rw [Nat.mul_assoc] at gg
  simp only [Nat.add_mul,Nat.mul_assoc 20,Nat.mul_assoc 2 (d*v)] at used
  rcases Nat.le_total (min d 2000*r) 600000 with l|h
  · rw [Nat.min_eq_left l] at used;omega
  · rw [Nat.min_eq_right h] at used;omega

-- The selected minimum is a lower bound on each corresponding ideal
-- margin and lies within the same common budget of the ideal minimum.
def Bounded (rows : List Row) (k budget : Nat) (ideal : Row → Nat) :=
  ∀ q ∈ rows, q.1*k ≤ ideal q ∧ ideal q ≤ q.1*k+budget

theorem minimum_bound (p : Profile) (k budget : Nat) (ideal : Row → Nat)
    (bounds : Bounded ((p.arrival.1.toNat,0)::scores (params p.r) p.xs 0) k budget ideal) :
    let rows := (p.arrival.1.toNat,0)::scores (params p.r) p.xs 0
    (∀ q ∈ rows, p.out.1.toNat*k ≤ ideal q) ∧
    ∃ q ∈ rows, ideal q ≤ p.out.1.toNat*k+budget := by
  have low := minimum_image p.scanCall (planned_image p.planner).1 p.domain
  rw [p.wires.2.2.2] at low
  have witness := List.mem_of_find?_eq_some low.2
  exact ⟨fun q m => Nat.le_trans (Nat.mul_le_mul_right k (low.1 q m)) (bounds q m).1,
    _,witness,(bounds _ witness).2⟩
end GlideRV
