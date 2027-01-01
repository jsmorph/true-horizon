import rv32.glide.Numerics
import rv32.glide.QuantProof
open P4
namespace GlideRV
set_option maxHeartbeats 6000000
set_option maxRecDepth 13000

private theorem expression (r : Regs) (z : r 0 = 0) :
    let a := r 10 % 2147483648 + 8388608
    let b := (outputs a (r 11) 0).1
    let m := (b+1)/2
    let sign := r 10 / 2147483648
    (result nearest r).1 = m-sign*m-sign*m := by
  simp [result,nearest,quant,outputs,rounded,endpoints,Stream.mul,Stream.plus,Stream.sub,
    Stream.lt,div,rem,li,choose,evaluate,Op.write,Op.result,z,sext,quotient,remainder]

-- Half-open error interval fixes the direction of exact ties.
def NearestRule (r : Regs) (y : W × W) : Prop :=
  let a := (r 10).toNat % 2147483648
  let n := significand a * (r 11).toNat
  let d := denominator a
  0 < (r 11).toNat → (r 11).toNat ≤ 10000 → exponent a ≤ 143 →
  ∃ m : Nat, m ≤ 2147483647 ∧ m*d*2 ≤ n*2+d ∧ n*2 < m*d*2+d ∧
    y.1 = if (r 10).toNat < 2147483648 then UInt32.ofNat m else -UInt32.ofNat m

private theorem twos (a k b : Nat) {u : Nat} (hk : k ≤ 10000) (he : exponent a ≤ 143)
    (p : DownUp (a+8388608) k b u) :
    b*denominator a ≤ significand a*k*2 ∧
    significand a*k*2 < (b+1)*denominator a ∧ b ≤ 4294967293 := by
  have e : exponent (a+8388608) = exponent a+1 := by unfold exponent;omega
  have frac : (a+8388608)%8388608 = a%8388608 := by omega
  have s : significand (a+8388608) = a%8388608+8388608 := by
    simp [significand,e,frac]
  have sm := Nat.mul_le_mul (show significand (a+8388608) ≤ 16777215 by rw [s];omega) hk
  have den : 2^6 ≤ denominator (a+8388608) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2);omega
  obtain ⟨lo,hi,_⟩ := p
  have bound := Nat.mul_le_mul_left b den
  by_cases h : exponent a = 0
  · have dn : denominator (a+8388608) = 2^149 := by unfold denominator;rw [e,h];rfl
    have dn' : denominator a = 2^149 := by unfold denominator;rw [h];rfl
    have smaller := Nat.mul_le_mul (show significand a ≤ 8388607 by
      simp only [significand,h,↓reduceIte];omega) hk
    rw [dn] at lo
    rw [dn']
    have : b = 0 := by omega
    subst b;simp only [Nat.zero_mul,Nat.zero_add,Nat.one_mul];omega
  · have d : denominator a = denominator (a+8388608)*2 := by
      unfold denominator;rw [e,←Nat.pow_succ]
      apply congrArg (fun n : Nat => 2^n)
      omega
    have eq : significand a = significand (a+8388608) := by simp [ significand,h,e,frac]
    rw [d,eq,←Nat.mul_assoc,←Nat.mul_assoc (b+1)]
    omega

theorem nearest_correct (r : Regs) (z : r 0 = 0) : NearestRule r (result nearest r) := by
  simp only [NearestRule]
  intro hk hk' he
  let a := (r 10).toNat%2147483648
  let w := r 10 % 2147483648 + 8388608
  have aw : w.toNat = a+8388608 := by
    simp only [w,a,UInt32.toNat_add,UInt32.toNat_mod,UInt32.reduceToNat]
    unfold exponent at he;omega
  have e : exponent w.toNat ≤ 144 := by rw [aw];unfold exponent at *;unfold a;omega
  have q := rounding w (r 11) hk hk' e
  let b := (rounded w (r 11)).1
  have f : (outputs w (r 11) 0).1 = b := by
    have fit : w < 2147483648 := by
      rw [UInt32.lt_iff_toNat_lt];unfold exponent at e;simp;omega
    rw [UInt32.lt_iff_toNat_lt] at fit
    have rem : w%2147483648 = w := by
      apply UInt32.toNat_inj.mp; rw [UInt32.toNat_mod,Nat.mod_eq_of_lt fit]
    have div : w/2147483648 = 0 := by
      apply UInt32.toNat_inj.mp; rw [UInt32.toNat_div,Nat.div_eq_of_lt fit];rfl
    simp [outputs,rem,div,endpoints,b]
  rw [aw] at q
  obtain ⟨lo,hi,bound⟩ := twos a (r 11).toNat b.toNat hk' he q
  let m := (b+1)/2
  have half : m.toNat = (b.toNat+1)/2 := by
    simp only [m,UInt32.toNat_div,UInt32.toNat_add,UInt32.reduceToNat]
    omega
  let d := denominator a
  have l := Nat.mul_le_mul_right d (show m.toNat*2 ≤ b.toNat+1 by omega)
  have u := Nat.mul_le_mul_right d (show b.toNat+1 ≤ m.toNat*2+1 by omega)
  rw [Nat.mul_right_comm,Nat.add_mul,Nat.one_mul] at l
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_right_comm] at u
  unfold d at *
  rw [Nat.add_mul,Nat.one_mul] at hi
  unfold a at lo hi l u
  refine ⟨m.toNat,by omega,by omega,by omega,?_⟩
  have hh := expression r z
  simp only [show r 10 % 2147483648 + 8388608 = w from rfl,f] at hh
  rw [hh,UInt32.ofNat_toNat]
  split
  · rename_i h
    have h0 : r 10/2147483648 = 0 := by
      apply UInt32.toNat_inj.mp;rw [UInt32.toNat_div];simp;omega
    simp [h0,m]
  · rename_i h
    have h1 : r 10/2147483648 = 1 := by
      apply UInt32.toNat_inj.mp;rw [UInt32.toNat_div];simp;have := (r 10).toNat_lt;omega
    simp [h1,m]
end GlideRV
