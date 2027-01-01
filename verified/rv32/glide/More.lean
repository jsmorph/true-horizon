import rv32.glide.LoopFile
import rv32.glide.Pipeline
open P4
namespace GlideRV

def PlanRule (r : Regs) (y : W × W) : Prop :=
  0 < (r 10).toNat → 0 < (r 11).toNat → 0 < (r 12).toNat →
  ∀ n : Nat, n ≤ y.1.toNat ↔ n*(r 11).toNat < (r 10).toNat ∧
    n*(r 11).toNat*(r 12).toNat ≤ 750000000

theorem plan_correct (r : Regs) (_ : r 0 = 0) : PlanRule r (result plan r) := by
  intro ha hb hc n
  have e : (result plan r).1.toNat = min ((r 10+4294967295)/r 11).toNat
      ((750000000/r 12)/r 11).toNat := by
    have b : r 11 ≠ 0 := by intro h;rw [h] at hb;contradiction
    have c : r 12 ≠ 0 := by intro h;rw [h] at hc;contradiction
    rw [← Stream.lower]
    simp [plan,result,Stream.cap,Stream.lt,select,choose,evaluate,li,Op.write,Op.result,sext,quotient,b,c]
  rw [e]
  have sub : (r 10+4294967295).toNat = (r 10).toNat-1 := by
    have := (r 10).toNat_lt
    simp only [UInt32.toNat_add,UInt32.reduceToNat];omega
  have minEq (a b : Nat) : n ≤ min a b ↔ n ≤ a ∧ n ≤ b := by omega
  simp only [UInt32.toNat_div,sub,UInt32.reduceToNat,minEq,
    Nat.le_div_iff_mul_le hb,Nat.le_div_iff_mul_le hc]
  omega
end GlideRV
