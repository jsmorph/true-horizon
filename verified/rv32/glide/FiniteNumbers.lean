import rv32.glide.FiniteMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.Finite
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

def finite (x : W) : Bool := decide (Guard.mag x < 0x7f800000)

theorem absolute (x : W) : (x &&& 0x7fffffff).toNat = Guard.mag x := by
  rw [UInt32.toNat_and]
  change x.toNat &&& (2^31-1) = x.toNat % 2^31
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem compare (x : W) : PacketTail.leWord (x &&& 0x7fffffff) 0x7f7fffff = P4.flag (finite x) := by
  let y := x &&& 0x7fffffff
  change PacketTail.leWord y 0x7f7fffff = _
  have ay : y.toNat = Guard.mag x := absolute x
  have bound : Guard.mag x < 2^31 := Nat.mod_lt _ (by decide)
  have positive : y < 0x80000000 := by
    rw [UInt32.lt_iff_toNat_lt,ay]
    exact bound
  have mag : Guard.mag y = Guard.mag x := by
    unfold Guard.mag
    rw [ay,Nat.mod_eq_of_lt bound]
    rfl
  have posLimit : (0x7f7fffff : W) < 0x80000000 := by decide
  have ordLimit : Guard.ordered 0x7f7fffff = 0x7f7fffff := by decide +kernel
  have nanLimit : Guard.nan 0x7f7fffff = false := by decide +kernel
  unfold PacketTail.leWord finite Guard.nan
  rw [mag]
  have ord : Guard.ordered y = (Guard.mag x : Int) := by rw [Guard.ordered,ite_eq_left positive,mag]
  rw [ord,ordLimit]
  change P4.flag (!decide (0x7f800000 < Guard.mag x) && !false &&
    decide ((Guard.mag x : Int) ≤ 0x7f7fffff)) = P4.flag (decide (Guard.mag x < 0x7f800000))
  apply congrArg P4.flag
  by_cases h : Guard.mag x < 0x7f800000
  · have a : ¬ 0x7f800000 < Guard.mag x := by omega
    have b : (Guard.mag x : Int) ≤ 0x7f7fffff := by omega
    simp [h,a,b]
  · have b : ¬ (Guard.mag x : Int) ≤ 0x7f7fffff := by omega
    simp [h,b]

theorem flags_value (m : M) (low : m.low < 16) :
    (flags m).toNat = m.low.toNat + if m.base.fp.invalid then 16 else 0 := by
  have h : m.low.toNat < 16 := low
  cases eq : m.base.fp.invalid with
  | true => simp only [flags,eq,ite_true,UInt32.toNat_add,UInt32.reduceToNat,Nat.mod_eq_of_lt (show m.low.toNat+16 < 2^32 by omega)]
  | false => simp [flags,eq]

theorem flags_low (m : M) (low : m.low < 16) : flags m &&& 15 = m.low := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and]
  change (flags m).toNat &&& (2^4-1) = m.low.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod,flags_value m low]
  have h : m.low.toNat < 16 := low
  split <;> omega

theorem flags_invalid (m : M) (low : m.low < 16) : (flags m &&& 16 != 0) = m.base.fp.invalid := by
  have h : m.low.toNat < 16 := low
  have div : ((flags m &&& 16).toNat)/16 = (flags m).toNat/16 &&& 1 := by
    rw [UInt32.toNat_and]
    exact Nat.and_div_two_pow (n:=4)
  have mod : ((flags m &&& 16).toNat)%16 = 0 := by
    rw [UInt32.toNat_and]
    change ((flags m).toNat &&& 16) % 2^4 = 0
    rw [Nat.and_mod_two_pow]
    simp
  cases eq : m.base.fp.invalid with
  | true =>
    have d : (flags m).toNat/16 = 1 := by rw [flags_value m low,eq];simp only [ite_true];omega
    rw [d] at div
    change (flags m &&& 16).toNat/16 = 1 at div
    have nz : flags m &&& 16 ≠ 0 := by intro eq;rw [eq] at div;contradiction
    simp [nz]
  | false =>
    have d : (flags m).toNat/16 = 0 := by rw [flags_value m low,eq];simp only [Bool.false_eq_true,ite_false,Nat.add_zero];omega
    rw [d] at div
    change (flags m &&& 16).toNat/16 = 0 at div
    have eq0 : (flags m &&& 16).toNat = 0 := by omega
    have z : flags m &&& 16 = 0 := UInt32.toNat_inj.mp eq0
    rw [z]
    rfl

end GlideRV.Bridge.Glue.Flow.Finite
