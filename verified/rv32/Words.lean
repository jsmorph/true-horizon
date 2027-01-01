import rv32.Steps
open LeanExe.RV32
namespace Dwell
set_option maxHeartbeats 1500000

def key (raw : UInt32) : UInt32 := ((raw + 1) <<< 16) >>> 16
def cell (base id : UInt32) : UInt32 := base + ((id >>> 5) <<< 2) + 24
def mask (id : UInt32) : UInt32 := 1 <<< (id % 32)
def Seen (base : UInt32) (m : Mem) (id : UInt32) : Prop :=
  load32 m (cell base id) &&& mask id ≠ 0

theorem key_spec (raw : UInt32) (bound : raw.toNat ≤ 65535) :
    (key raw).toNat = if raw.toNat = 65535 then 0 else raw.toNat + 1 := by
  simp only [key, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, UInt32.toNat_add,
    UInt32.reduceToNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
  split <;> omega

theorem key_bound (raw : UInt32) : (key raw).toNat < 65536 := by
  simp only [key, UInt32.toNat_shiftRight, UInt32.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
  have hb := ((raw + 1) <<< (16 : UInt32)).toNat_lt
  omega

def Fits (base : UInt32) : Prop := base.toNat % 4 = 0 ∧ base.toNat + 8216 ≤ 2^32

theorem cell_nat {base id : UInt32} (fit : Fits base) (hi : id.toNat < 65536) :
    (cell base id).toNat = base.toNat + (id.toNat / 32)*4 + 24 := by
  unfold Fits at fit
  simp only [cell, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, UInt32.toNat_add,
    UInt32.reduceToNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
  omega

theorem inside {base id : UInt32} (fit : Fits base) (hi : id.toNat < 65536) :
    Slot base (cell base id) := by
  unfold Slot
  rw [← UInt32.toNat_inj, UInt32.toNat_mod, cell_nat fit hi]
  unfold Fits at fit
  simp only [UInt32.reduceToNat]
  omega

end Dwell
