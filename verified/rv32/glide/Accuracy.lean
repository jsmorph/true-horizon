import rv32.glide.Chain
namespace GlideRV
set_option maxHeartbeats 1800000

-- All inequalities use exact integers. The denominator can include an
-- arbitrary power of two, so no floating-point oracle is needed.
def Up (k a n : Nat) := n ≤ a*k ∧ a*k ≤ n+k
def Down (k a n : Nat) := a*k ≤ n ∧ n < a*k+k

theorem adjacent {n d lo hi : Nat} (h : lo*d ≤ n ∧ n < (lo+1)*d ∧
    n ≤ hi*d ∧ hi*d < n+d) (hd : 0 < d) : lo ≤ hi ∧ hi ≤ lo+1 := by
  rw [Nat.add_mul,Nat.one_mul] at h
  constructor
  · apply Classical.byContradiction;intro ne
    have := Nat.mul_le_mul_right d (show hi+1 ≤ lo by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  · apply Classical.byContradiction;intro ne
    have := Nat.mul_le_mul_right d (show lo+2 ≤ hi by omega)
    rw [Nat.add_mul] at this
    omega

-- The no-wrap hypothesis is expressed on the *input* rational value.
theorem quant_image {r y} (call : Called pc_quant app_quant quant r y)
    (hk : 0 < (r 11).toNat) (hk' : (r 11).toNat ≤ 10000)
    (he : exponent ((r 10).toNat % 2147483648) ≤ 144) :
    let a := (r 10).toNat % 2147483648
    let n := significand a*(r 11).toNat
    let d := denominator a
    let b := (r 12).toNat
    let pos := (r 10).toNat < 2147483648
    let m := if pos then b*d+n else b*d-n
    (if pos then b*d+n ≤ 4294967295*d else n ≤ b*d) →
      Down d y.1.toNat m ∧ Up d y.2.toNat m ∧ y.2.toNat*d < m+d ∧
      y.1.toNat ≤ y.2.toNat ∧ y.2.toNat ≤ y.1.toNat+1 := by
  intro a n d b pos m h
  obtain ⟨l,u,p,q⟩ := post quant_file.2.2 call hk hk' he
  change l.toNat*d ≤ n ∧ n < (l.toNat+1)*d ∧ n ≤ u.toNat*d ∧ u.toNat*d < n+d at p
  have hd : 0 < d := Nat.pow_pos (by decide)
  obtain ⟨lu,ul⟩ := adjacent p hd
  rw [Nat.add_mul,Nat.one_mul] at p
  rw [q]
  by_cases sign : (r 10).toNat < 2147483648
  · have fit : b + u.toNat ≤ 4294967295 := by
      have le : b*d+n ≤ 4294967295*d := by simpa [pos,sign] using h
      apply Classical.byContradiction;intro ne
      have z := Nat.mul_le_mul_right d (show 4294967296 ≤ b+u.toNat by omega)
      rw [Nat.add_mul] at z
      omega
    simp only [ite_eq_left sign,Down,Up,m,pos,UInt32.toNat_add,
      Nat.mod_eq_of_lt (show (r 12).toNat+l.toNat < 2^32 by omega),
      Nat.mod_eq_of_lt (show (r 12).toNat+u.toNat < 2^32 by omega),Nat.add_mul]
    unfold b;omega
  · have le : n ≤ b*d := by simpa [pos,sign] using h
    have fit : u.toNat ≤ b := by
      apply Classical.byContradiction;intro ne
      have z := Nat.mul_le_mul_right d (show b+1 ≤ u.toNat by omega)
      rw [Nat.add_mul,Nat.one_mul] at z
      omega
    have sub (w : W) (hw : w.toNat ≤ b) : (r 12-w).toNat = b-w.toNat := by
      rw [UInt32.toNat_sub];have := (r 12).toNat_lt;omega
    simp only [ite_eq_right sign,Down,Up,m,pos,sub u fit,sub l (by omega),Nat.sub_mul]
    omega

theorem product_error {a b A B k : Nat} (ha : Up k a A) (hb : Up k b B) :
    A*B ≤ a*b*(k*k) ∧ a*b*(k*k) ≤ A*B+(a+b)*(k*k) := by
  have eq : a*b*(k*k) = a*k*(b*k) := by ac_rfl
  rw [eq]
  refine ⟨Nat.mul_le_mul ha.1 hb.1,?_⟩
  have l := Nat.mul_le_mul_right (b*k) ha.2
  have r := Nat.mul_le_mul_left A hb.2
  have t := Nat.mul_le_mul_right k ha.1
  rw [Nat.add_mul] at l
  rw [Nat.mul_add] at r
  rw [Nat.add_mul,← Nat.mul_assoc a,← Nat.mul_assoc b,Nat.mul_comm (b*k) k]
  omega

theorem cap_error {a A k : Nat} (ha : Up k a A) (cap : Nat) :
    Up k (min a cap) (min A (cap*k)) := by
  unfold Up at *
  rcases Nat.le_total a cap with l|g
  · have := Nat.mul_le_mul_right k l
    rw [Nat.min_eq_left l];omega
  · have := Nat.mul_le_mul_right k g
    rw [Nat.min_eq_right g];omega

-- A, G in biased centifeet, D in milli-NM, V in ft/NM and R in ft,
-- all multiplied by k. A is after exact turn and energy debits. The
-- allowed start deficit includes two upward debits and altitude flooring.
def ErrorBand (k a g d v r m A G D V R : Nat) :=
  let cost := m*(k*k)+20*(G*k)+2*(D*V)+min D (2000*k)*R
  let available := 2000000000*(k*k)+20*(A*k)
  cost ≤ available ∧ available ≤ cost+(4040+2*(d+v)+min d 2000+r)*(k*k) ∧
  a*k ≤ A ∧ g*k ≥ G

theorem arrival_bound {x y} (call : Called pc_point app_point point x y)
    (field : (x 15).toNat = 1) (known : (x 16).toNat = 1) :
    let a := (x 10).toNat
    let g := (x 13).toNat
    let d := (x 12).toNat
    let v := (x 11).toNat
    let r := (x 14).toNat
    a ≤ 20000000 → g ≤ 20000000 → d ≤ 80000 → v ≤ 50000 → r ≤ 5000 →
    d*v ≤ 750000000 → ∀ k A G D V R : Nat, 0 < k →
    a*k ≤ A → A ≤ a*k+201*k → Up k g G → Up k d D → Up k v V → Up k r R →
    ErrorBand k a g d v r y.1.toNat A G D V R := by
  intro a g d v r ha hg hd hv hr hl k A G D V R _ low high hg' hd' hv' hr'
  have e := (post point_file.2.2 call ha hv hd hg hr hl (by omega) (by omega)).1
  rw [ite_eq_left field] at e
  have eq := congrArg (· * (k*k)) e
  change (y.1.toNat+(20*g+2*(d*v))+min d 2000*r)*(k*k) = (2000000000+20*a)*(k*k) at eq
  simp only [Nat.add_mul,Nat.mul_assoc 20,Nat.mul_assoc 2 (d*v)] at eq
  have al := Nat.mul_le_mul_right k low
  have ah := Nat.mul_le_mul_right k high
  have gl := Nat.mul_le_mul_right k hg'.1
  have gh := Nat.mul_le_mul_right k hg'.2
  simp only [Nat.add_mul,Nat.mul_assoc] at al ah gl gh
  have loss := product_error hd' hv'
  have due := product_error (cap_error hd' 2000) hr'
  simp only [Nat.add_mul] at loss due
  refine ⟨?_,?_,low,hg'.1⟩
  · omega
  · simp only [Nat.add_mul,Nat.mul_assoc 2];omega
end GlideRV
