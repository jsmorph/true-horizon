import rv32.glide.Numerics
import rv32.glide.Equations
namespace GlideRV
open P4 GlideRV.Stream
set_option maxHeartbeats 3000000

private theorem split_eval (a b : body) (r : Regs) :
    evaluate (a++b) r = evaluate b (evaluate a r) := by
  induction a generalizing r with
  | nil => rfl
  | cons x a ih => exact ih _

def Bracket (r : Regs) (n x : Nat) :=
  let a := (r 10).toNat
  (r 5).toNat = x ∧ (r 6).toNat = 2^n ∧ r 7 = 2 ∧
  a+2^n ≤ 4096 ∧ a*a ≤ x ∧ x < (a+2^n)*(a+2^n)

private theorem begin_root (r : Regs) (z : r 0 = 0)
    (hv : (r 10).toNat ≤ 3000) (hc : (r 11).toNat ≤ 10000) :
    Bracket (evaluate rootInit r) 12
      ((r 10).toNat*(r 10).toNat - (r 11).toNat*(r 11).toNat) := by
  have v := Nat.mul_le_mul hv hv
  have c := Nat.mul_le_mul hc hc
  have eq : ((r 10*r 10-r 11*r 11)*bit (r 11) (r 10)).toNat =
      (r 10).toNat*(r 10).toNat - (r 11).toNat*(r 11).toNat := by
    unfold bit
    simp only [UInt32.lt_iff_toNat_lt]
    split
    · rename_i h
      have l := Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h)
      simp only [UInt32.mul_one,UInt32.toNat_sub,UInt32.toNat_mul]
      omega
    · rename_i h
      have l := Nat.mul_le_mul (Nat.le_of_not_lt h) (Nat.le_of_not_lt h)
      simp [Nat.sub_eq_zero_of_le l]
  simp [Bracket,rootInit,li,sub,mul,lt,evaluate,Op.write,Op.result,sext,z,eq]
  omega

private theorem root_step (r : Regs) (n x : Nat) (h : Bracket r (n+1) x) :
    Bracket (evaluate rootStep r) n x := by
  let a := (r 10).toNat
  let d := 2^n
  let m := r 10 + r 6/2
  have w : 2^(n+1) = d+d := by rw [Nat.pow_succ];omega
  simp only [Bracket,w] at h
  obtain ⟨rad,width,two,limit,lo,hi⟩ := h
  have half : (r 6/2).toNat = d := by rw [UInt32.toNat_div,width];simp;omega
  have mid : m.toNat = a+d := by
    rw [show m = _ from rfl,UInt32.toNat_add,half]; unfold a;omega
  have midLimit : m.toNat ≤ 4096 := by unfold a at mid;omega
  have square : (m*m).toNat = (a+d)*(a+d) := by
    rw [UInt32.toNat_mul,Nat.mod_eq_of_lt (by have := Nat.mul_le_mul midLimit midLimit;omega),mid]
  have next : evaluate rootStep r 10 = m-bit (r 5) (m*m)*(r 6/2) := by
    simp [rootStep,m,mul,lt,plus,sub,div,evaluate,Op.write,Op.result,two,quotient]
  have fixed : evaluate rootStep r 5 = r 5 ∧ evaluate rootStep r 6 = r 6/2 ∧
      evaluate rootStep r 7 = 2 := by
    simp [rootStep,mul,lt,plus,sub,div,evaluate,Op.write,Op.result,two,quotient]
  simp only [Bracket,fixed.1,fixed.2.1,fixed.2.2,rad,half,next,bit,
    UInt32.lt_iff_toNat_lt,square,show 2^n = d from rfl]
  split
  · have back : (m-1*(r 6/2)).toNat = a := by
      rw [UInt32.one_mul,UInt32.toNat_sub,mid,half];unfold a;omega
    rw [back]
    unfold a at *
    exact ⟨trivial,trivial,trivial,by omega,lo,by assumption⟩
  · rw [UInt32.zero_mul,UInt32.sub_zero,mid,Nat.add_assoc]
    unfold a at *
    exact ⟨trivial,trivial,trivial,limit,by omega,hi⟩

private theorem narrow (n : Nat) (r : Regs) (x : Nat) (h : Bracket r n x) :
    Bracket (evaluate (bisect n) r) 0 x := by
  induction n generalizing r with
  | zero => exact h
  | succ n ih => rw [bisect,split_eval];exact ih _ (root_step _ _ _ h)

def ForwardRule (r : Regs) (y : W × W) :=
  let v := (r 10).toNat
  let c := (r 11).toNat
  let a := y.1.toNat
  v ≤ 3000 → c ≤ 10000 →
    a ≤ 4095 ∧ a*a ≤ v*v-c*c ∧ v*v-c*c < (a+1)*(a+1)

theorem forward_correct (r : Regs) (z : r 0 = 0) : ForwardRule r (result forward r) := by
  unfold ForwardRule
  intro v c a hv hc
  obtain ⟨_,_,_,lim,lo,hi⟩ := narrow 12 _ _ (begin_root r z hv hc)
  simp only [a,result,forward,split_eval,Nat.pow_zero] at *
  exact ⟨by omega,lo,hi⟩
def PermitRule (r : Regs) (y : W × W) : Prop :=
  y.1 = if (r 10).toNat ≤ 20000000 ∧ 0 < (r 11).toNat ∧ (r 11).toNat ≤ 50000 then 1 else 0

theorem permit_correct (r : Regs) (z : r 0 = 0) : PermitRule r (result permit r) := by
  simp [PermitRule,result,permit,li,mul,lt,evaluate,Op.write,Op.result,sext,z,bit,
    UInt32.lt_iff_toNat_lt]
  repeat' first | rfl | omega | split

end GlideRV
