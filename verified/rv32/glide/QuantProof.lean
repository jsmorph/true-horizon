import rv32.glide.Quant
import rv32.glide.Rules
open P4
namespace GlideRV
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem quant_eq (r : Regs) (z : r 0 = 0) : result quant r = outputs (r 10) (r 11) (r 12) := by
  simp [result,quant,outputs,rounded,endpoints,Stream.mul,Stream.plus,Stream.sub,Stream.lt,div,
    rem,li,choose,evaluate,Op.write,Op.result,z,sext,quotient,remainder]

-- The magnitude of a finite binary32 number with exponent at most 144
-- is significand / denominator. Subnormals have no implicit leading bit.
def exponent (a : Nat) := a/8388608
def significand (a : Nat) := a%8388608 + if exponent a = 0 then 0 else 8388608
def denominator (a : Nat) := 2^(150-max 1 (exponent a))
def DownUp (a k lo hi : Nat) : Prop :=
  let n := significand a*k
  let d := denominator a
  lo*d ≤ n ∧ n < (lo+1)*d ∧ n ≤ hi*d ∧ hi*d < n+d

private theorem large_shift (a k : W) (hk : 0 < k.toNat) (hk' : k.toNat ≤ 10000)
    (he : a.toNat/8388608 ≤ 112) :
    DownUp a.toNat k.toNat 0 (bit 0 a).toNat := by
  have sm : significand a.toNat ≤ 16777215 := by unfold significand;split <;> omega
  have bound := Nat.mul_le_mul sm hk'
  have den : 2^38 ≤ denominator a.toNat := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2);unfold exponent;omega
  have tiny : significand a.toNat*k.toNat < denominator a.toNat := by omega
  simp only [DownUp,bit,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]
  split
  · rename_i h
    have pos : 0 < significand a.toNat := by
      unfold significand exponent;split <;> omega
    have := Nat.mul_pos pos hk
    simp only [UInt32.reduceToNat,Nat.zero_mul,Nat.one_mul];omega
  · have v : significand a.toNat = 0 := by unfold significand exponent;split <;> omega
    simp only [v,UInt32.reduceToNat,Nat.zero_mul];omega

-- Restore the discarded six bits explicitly before bounding the residual.
private theorem division (q u n d : Nat) (split6 : n = 64*q+u) (small : u < 64)
    (pos : 0 < d) :
    let lo := q/d
    let hi := lo + if 0 < q%d + u then 1 else 0
    lo*(64*d) ≤ n ∧ n < (lo+1)*(64*d) ∧ n ≤ hi*(64*d) ∧ hi*(64*d) < n+64*d := by
  have eq := Nat.mod_add_div q d
  have lt := Nat.mod_lt q pos
  dsimp only
  split <;> simp only [Nat.add_mul,Nat.one_mul,Nat.add_zero,
    Nat.mul_left_comm (q/d) 64 d,Nat.mul_comm (q/d) d] <;> omega

private theorem shift_value (e : W) (he : 112 < e.toNat) (hh : e.toNat ≤ 144) :
    ((1 : W) <<< ((144-e)%32)).toNat = 2^(144-e.toNat) := by
  have shift : (144-e).toNat = 144-e.toNat := by
    rw [UInt32.toNat_sub];simp only [UInt32.reduceToNat];omega
  simp only [UInt32.toNat_shiftLeft,UInt32.toNat_mod,UInt32.reduceToNat,shift,Nat.shiftLeft_eq,
    Nat.one_mul,Nat.mod_eq_of_lt (show 144-e.toNat < 32 by omega)]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem rounding (a k : W) (hk : 0 < k.toNat) (hk' : k.toNat ≤ 10000)
    (he : exponent a.toNat ≤ 144) :
    DownUp a.toNat k.toNat (rounded a k).1.toNat (rounded a k).2.toNat := by
  let e := a / 8388608
  let m := a % 8388608 + 8388608
  let u := m%64*k
  let q := m/64*k+u/64
  let d := (1 : W) <<< ((144-e)%32)
  have ev : e.toNat = exponent a.toNat := by rw [show e = a / 8388608 from rfl, UInt32.toNat_div];rfl
  by_cases h : exponent a.toNat ≤ 112
  · have small : bit 112 e = 0 := by
      simp only [bit,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat,ev];split <;> first | rfl | omega
    change DownUp _ _ (quotient q d * bit 112 e).toNat
      (bit 0 a + (quotient q d + bit 0 (remainder q d + u%64) - bit 0 a)*bit 112 e).toNat
    rw [small,UInt32.mul_zero,UInt32.mul_zero,UInt32.add_zero]
    exact large_shift a k hk hk' h
  have gate : bit 112 e = 1 := by
    simp only [bit,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat,ev];split <;> first | rfl | omega
  have dv : d.toNat = 2^(144-exponent a.toNat) := by
    exact (shift_value e (by omega) (by omega)).trans (by rw [ev])
  have dp : 0 < d.toNat := by rw [dv]; exact Nat.pow_pos (by decide)
  have nz : d ≠ 0 := by intro hz;rw [hz] at dp;contradiction
  have mv : m.toNat = significand a.toNat := by
    simp only [m,UInt32.toNat_add,UInt32.toNat_mod,UInt32.reduceToNat,significand]
    split <;> omega
  have mb : m.toNat ≤ 16777215 := by rw [mv];unfold significand;split <;> omega
  have ub := Nat.mul_le_mul (show m.toNat%64 ≤ 63 by omega) hk'
  have qb := Nat.mul_le_mul (show m.toNat/64 ≤ 262143 by omega) hk'
  have uv : u.toNat = m.toNat%64*k.toNat := by
    simp only [u,UInt32.toNat_mul,UInt32.toNat_mod,UInt32.reduceToNat];omega
  have qv : q.toNat = m.toNat/64*k.toNat + u.toNat/64 := by
    simp only [q,UInt32.toNat_add,UInt32.toNat_mul,UInt32.toNat_div,UInt32.reduceToNat];omega
  have exact6 : significand a.toNat*k.toNat = 64*q.toNat+u.toNat%64 := by
    have id : m.toNat*k.toNat = u.toNat + 64*(m.toNat/64*k.toNat) := by
      rw [uv,← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]
    rw [← mv];omega
  have denom : denominator a.toNat = 64*d.toNat := by
    rw [denominator,dv,Nat.max_eq_right (by omega),show 150-exponent a.toNat =
      6+(144-exponent a.toNat) by omega,Nat.pow_add]
  have rem0 : (q%d+u%64).toNat = q.toNat%d.toNat + u.toNat%64 := by
    have := Nat.mod_le q.toNat d.toNat
    simp only [UInt32.toNat_add,UInt32.toNat_mod,UInt32.reduceToNat];omega
  have high : (q/d+bit 0 (q%d+u%64)).toNat =
      q.toNat/d.toNat + if 0 < q.toNat%d.toNat+u.toNat%64 then 1 else 0 := by
    have room : q.toNat ≤ 2621440000 := by omega
    have := Nat.div_le_self q.toNat d.toNat
    simp only [UInt32.toNat_add,UInt32.toNat_div,bit,UInt32.lt_iff_toNat_lt,rem0,
      UInt32.reduceToNat];split <;> simp only [UInt32.reduceToNat] <;> apply Nat.mod_eq_of_lt <;> omega
  change DownUp _ _ (quotient q d * bit 112 e).toNat
    (bit 0 a + (quotient q d + bit 0 (remainder q d + u%64) - bit 0 a)*bit 112 e).toNat
  rw [gate,UInt32.mul_one,UInt32.mul_one,UInt32.add_comm (bit 0 a),UInt32.sub_add_cancel]
  simp only [quotient,remainder,nz,↓reduceIte,DownUp,denom,high,UInt32.toNat_div]
  exact division _ _ _ _ exact6 (by omega) dp

def QuantRule (r : Regs) (y : W × W) : Prop :=
  let a := (r 10).toNat % 2147483648
  0 < (r 11).toNat → (r 11).toNat ≤ 10000 → exponent a ≤ 144 →
  ∃ lo hi : W, DownUp a (r 11).toNat lo.toNat hi.toNat ∧
    y = if (r 10).toNat < 2147483648 then (r 12+lo,r 12+hi) else (r 12-hi,r 12-lo)

theorem quant_correct (r : Regs) (z : r 0 = 0) : QuantRule r (result quant r) := by
  rw [quant_eq _ z]
  simp only [QuantRule,outputs]
  intro hk hk' he
  let a := r 10 % 2147483648
  have av : a.toNat = (r 10).toNat % 2147483648 := by rw [show a = _ from rfl,UInt32.toNat_mod];rfl
  rw [← av] at he
  refine ⟨(rounded a (r 11)).1,(rounded a (r 11)).2,by rw [← av];exact rounding a _ hk hk' he,?_⟩
  have hb := (r 10).toNat_lt
  split
  · have sign : r 10/2147483648 = 0 := by
      simp only [← UInt32.toNat_inj,UInt32.toNat_div,UInt32.reduceToNat];omega
    rw [sign];simp [endpoints,a]
  · have sign : r 10/2147483648 = 1 := by
      simp only [← UInt32.toNat_inj,UInt32.toNat_div,UInt32.reduceToNat];omega
    rw [sign]
    have neg (b x y : W) : b+x-(x+y) = b-y := by
      have hx := x.toNat_lt
      have hy := y.toNat_lt
      have ha := b.toNat_lt
      simp only [← UInt32.toNat_inj,UInt32.toNat_sub,UInt32.toNat_add];omega
    simp only [endpoints,UInt32.mul_one]
    rw [neg,UInt32.add_comm (rounded (r 10 % 2147483648) (r 11)).1,neg]
end GlideRV
