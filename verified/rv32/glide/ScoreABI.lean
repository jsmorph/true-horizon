import rv32.glide.FP32Bounds
import rv32.glide.SpanCPU
open P4
namespace GlideRV.Bridge.Glue.ScoreABI
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000

-- The compiled sequence adds -2,000,000,000 to the unsigned code and
-- obtains the high half of the signed 64-bit value from the carry.
def low (x : W) := x+0x88ca6c00
def high (x : W) := (if low x < x then (1 : W) else 0)-1
def signedPair (lo hi : W) : Int := sint hi * 2^32 + lo.toNat

theorem subtract_bias (x : W) : signedPair (low x) (high x) = (x.toNat : Int)-2000000000 := by
  have bound := UInt32.toNat_lt x
  have lowNat : (low x).toNat = (x.toNat+2294967296)%4294967296 := by
    rw [low,UInt32.toNat_add]
    rfl
  by_cases h : x.toNat < 2000000000
  · have reduced : (low x).toNat = x.toNat+2294967296 := by
      rw [lowNat,Nat.mod_eq_of_lt (by omega)]
    have noCarry : ¬low x < x := by rw [UInt32.lt_iff_toNat_lt,reduced];omega
    have hi : high x = 0xffffffff := by rw [high,ite_eq_right noCarry];decide +kernel
    rw [signedPair,hi,show sint 0xffffffff = -1 by decide +kernel,reduced]
    change (-1 : Int) * 4294967296 + (((x.toNat+2294967296 : Nat) : Int)) = (x.toNat : Int)-2000000000
    omega
  · have reduced : (low x).toNat = x.toNat-2000000000 := by
      rw [lowNat]
      omega
    have carry : low x < x := by rw [UInt32.lt_iff_toNat_lt,reduced];omega
    have hi : high x = 0 := by rw [high,ite_eq_left carry];decide +kernel
    rw [signedPair,hi,show sint 0 = 0 by decide +kernel,reduced]
    change (0 : Int) * 4294967296 + ((x.toNat-2000000000 : Nat) : Int) = (x.toNat : Int)-2000000000
    omega

end GlideRV.Bridge.Glue.ScoreABI
