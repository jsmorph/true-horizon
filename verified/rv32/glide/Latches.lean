import rv32.glide.Choice
open P4 (sext)
namespace GlideRV
open GlideRV.Stream
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def age (now since : W) := (4294967296 + now.toNat - since.toNat)%4294967296

theorem elapsed (now since : W) : (now-since).toNat = age now since := by
  have hn := now.toNat_lt
  have hs := since.toNat_lt
  rw [UInt32.toNat_sub,age];omega

theorem positive (a : W) : bit 0 a = flag (a ≠ 0) := by
  simp only [bit,flag,UInt32.lt_iff_toNat_lt]
  by_cases z : a = 0
  · simp [z]
  · have h : 0 < a.toNat := by
      have h : a.toNat ≠ 0 := fun b => z (UInt32.toNat_inj.mp b)
      omega
    simp [h,z]

theorem distinct (a b : W) : bit 0 (a-b) = flag (a ≠ b) := by
  rw [positive]
  have e : a-b = 0 ↔ a = b := by
    constructor
    · intro h
      rw [← UInt32.sub_add_cancel a b,h,UInt32.zero_add]
    · intro h;rw [h,UInt32.sub_self]
  simp [flag,e]

theorem complement (p : Prop) [Decidable p] : 1-flag p = flag (¬p) := by
  by_cases h : p <;> simp [h,flag]

-- Command 0 clears the rival, 1 retains its original epoch, 2 starts a new epoch.
def SettleChoiceRule (x : Regs) (y : W × W) : Prop :=
  let contest := x 10 ≠ 0 ∧ x 11 ≠ 0 ∧ x 10 ≠ x 11 ∧
    ¬ ((x 13).toNat < 1600000 ∧ (x 12).toNat ≥ 1600000)
  y = if contest ∧ ¬(x 10 = x 14 ∧ age (x 16) (x 15) ≥ 3000)
      then (x 11,if x 10 = x 14 then 1 else 2) else (x 10,0)

def settleWords (b i h g r s n : W) :=
  let friend := 1-bit 0 (b-r)
  let hold := bit 0 b * bit 0 i * bit 0 (b-i) * (1-bit g 1600000*(1-bit h 1600000)) *
    (1-(1-bit (n-s) 3000)*friend)
  (select hold i b, (2-friend)*hold)

theorem settleChoice_correct (x : Regs) (z : x 0 = 0) : SettleChoiceRule x (result settleChoice x) := by
  have eq : result settleChoice x = settleWords (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) := by
    simp [settleChoice,settleWords,result,li,lt,sub,same,rev,mul,choose,select,
      evaluate,Op.write,Op.result,sext,z]
  have above (a b : W) : 1-bit a b = flag (a.toNat ≥ b.toNat) := invert _ _
  have below (a : W) : bit a 1600000 = flag (a.toNat < 1600000) := by
    simp [bit,flag,UInt32.lt_iff_toNat_lt]
  rw [eq]
  have sameKey (a b : W) : 1-bit 0 (a-b) = flag (a=b) := by
    rw [distinct,complement];by_cases h : a=b <;> simp [h,flag]
  have swap (p q : Prop) [Decidable p] [Decidable q] : flag p * flag q = flag (q ∧ p) := by
    rw [UInt32.mul_comm,both]
  unfold SettleChoiceRule settleWords
  dsimp only
  rw [sameKey,distinct,above (x 16-x 15),above (x 12),below,
    positive,positive,elapsed]
  simp only [UInt32.reduceToNat,swap (age _ _ ≥ 3000),both,complement,and_assoc]
  have pick (c : Prop) [Decidable c] :
      (select (flag c) (x 11) (x 10), (2 - flag (x 10 = x 14))*flag c) =
      if c then (x 11,if x 10 = x 14 then 1 else 2) else (x 10,0) := by
    by_cases a : c <;> by_cases b : x 10 = x 14 <;> simp [a,b,flag]
  exact pick _

def HoldRule (x : Regs) (y : W × W) : Prop :=
  let st := (x 10).toNat
  st < 4 → (x 11).toNat ≤ 1 → (x 12).toNat ≤ 1 →
    let active := 2 ≤ st
    let want := if active then x 12 = 1 else x 11 = 1
    let timeout := if active then (x 14).toNat else (x 13).toNat
    y = if ¬want then (if active then 2 else 0,x 15)
        else if st%2 = 0 then (if active then 3 else 1,x 16)
        else if age (x 16) (x 15) < timeout then (x 10,x 15)
        else (if active then 0 else 6,x 15)

def held (st set clear up down since now : W) :=
  let active := st/2
  let timing := st%2
  let want := select active clear set
  let delay := select active down up
  let flip := (1-bit (now-since) delay)*timing*want
  let rise := (1-active)*flip
  (select flip (1-active) active*2+(want-flip)+rise*2*2,
   select ((1-timing)*want) now since)

theorem hold_correct (x : Regs) (z : x 0 = 0) : HoldRule x (result hold x) := by
  have eq : result hold x = held (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) := by
    simp [hold,held,result,li,lt,sub,rem,div,rev,mul,mv,plus,choose,select,
      evaluate,Op.write,Op.result,sext,z,quotient,remainder]
  simp only [HoldRule,eq]
  intro h a b
  have states : x 10 = 0 ∨ x 10 = 1 ∨ x 10 = 2 ∨ x 10 = 3 := by
    simp only [← UInt32.toNat_inj,UInt32.reduceToNat];omega
  rcases states with t|t|t|t <;> rcases bin _ a with f|f <;> rcases bin _ b with g|g <;>
    simp [t,f,g,held,bit,UInt32.lt_iff_toNat_lt,elapsed] <;> split <;> rfl
end GlideRV
