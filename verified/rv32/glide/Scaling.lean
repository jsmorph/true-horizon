import rv32.glide.Filters
namespace GlideRV
open GlideRV.Stream
open P4 (sext)
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

def LevelsRule (r : Regs) (y : W × W) : Prop :=
  let code := (r 10).toNat
  let level := (r 11).toNat
  1800000000 ≤ code → code ≤ 2400000000 → level ≤ 4800000 →
    1800000000+125*y.1.toNat ≤ code ∧ code < 1800000000+125*(y.1.toNat+1) ∧
    y.1.toNat ≤ 4800000 ∧ y.2.toNat = 1800000000+125*level

theorem levels_correct (r : Regs) (z : r 0 = 0) : LevelsRule r (result levels r) := by
  have e : result levels r = ((r 10-1800000000)/125,r 11*125+1800000000) := by
    simp [result,levels,li,sub,div,mul,plus,evaluate,Op.write,Op.result,sext,z,quotient]
  simp only [e,LevelsRule,UInt32.toNat_div,UInt32.toNat_sub,UInt32.toNat_mul,
    UInt32.toNat_add,UInt32.reduceToNat]
  intro a b c
  omega

def signedRange (x : W) := x.toNat ≤ 100000000 ∨ 4194967296 ≤ x.toNat
def magnitude (x : W) := if x.toNat < 2147483648 then x.toNat else 4294967296-x.toNat
def headPart (x : W) := if x.toNat < 2147483648 then 0 else (magnitude x+9999)/10000
def tailPart (x : W) := if x.toNat < 2147483648 then x.toNat/10000 else 0
def crossPart (x : W) := (magnitude x+9999)/10000

def ResolveRule (r : Regs) (y : W × W) : Prop :=
  signedRange (r 10) → signedRange (r 11) →
    y.1.toNat/65536 = headPart (r 10) ∧ y.1.toNat%65536 = tailPart (r 10) ∧
    y.2.toNat = crossPart (r 11) ∧ y.1.toNat/65536 ≤ 10000 ∧
    y.1.toNat%65536 ≤ 10000 ∧ y.2.toNat ≤ 10000

theorem resolve_correct (r : Regs) (z : r 0 = 0) : ResolveRule r (result resolve r) := by
  have e : result resolve r =
      (select (bit (r 10) 2147483648) (r 10/10000) (((0-r 10+9999)/10000)*65536),
       (select (bit (r 11) 2147483648) (r 11) (0-r 11)+9999)/10000) := by
    simp [result,resolve,li,lt,sub,div,mul,plus,choose,select,evaluate,Op.write,
      Op.result,sext,z,quotient]
  simp only [e,ResolveRule,signedRange,bit,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat,
    headPart,tailPart,crossPart,magnitude]
  intro a b
  have := (r 10).toNat_lt
  have := (r 11).toNat_lt
  by_cases ha : (r 10).toNat < 2147483648 <;> by_cases hb : (r 11).toNat < 2147483648 <;>
    simp only [ha,hb,↓reduceIte,yes,no,UInt32.toNat_mul,UInt32.toNat_div,
      UInt32.toNat_add,UInt32.toNat_sub,UInt32.reduceToNat] <;> omega
end GlideRV

namespace GlideRV
open GlideRV.Stream
open P4 (sext)
def PaceRule (r : Regs) (y : W × W) : Prop :=
  y.1.toNat = (if r 12 = 0 then 3000 else max 200 (min (age (r 10) (r 11)) 5000)) ∧
  y.2 = (if r 12 = 0 then r 13 else r 12)

theorem pace_correct (r : Regs) (z : r 0 = 0) : PaceRule r (result pace r) := by
  let d := r 10-r 11
  let a := select (bit d 5000) d 5000
  have h : result pace r = (select (bit 0 (r 12)) (select (bit a 200) 200 a) 3000,
      select (bit 0 (r 12)) (r 12) (r 13)) := by
    simp [result,pace,cap,a,d,select,choose,lt,li,sub,evaluate,Op.write,Op.result,z,sext]
  have e : a.toNat = min (age (r 10) (r 11)) 5000 := by unfold a d;rw [lower,elapsed];rfl
  rw [h]
  by_cases cold : r 12 = 0
  · simp [PaceRule,cold,positive,flag]
  simp only [PaceRule,positive,flag,ne_eq,cold,not_false_eq_true,↓reduceIte,yes,and_true]
  simp only [bit,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]
  split <;> simp only [yes,no,UInt32.reduceToNat] <;> omega
end GlideRV
