import rv32.glide.Barrier
import rv32.glide.ThroughCopy
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 3700000
set_option maxRecDepth 10000

def cap : Slice := ⟨0x401e1120,glideApp% 0x401e1120 4,dataWord% 0x401e1120⟩
def limit : W := 0x43700000

-- Binary32 FMIN.S with the finite positive cap, then FMAX.S with +0.
-- One NaN selects the numeric operand. The input may be any bit pattern.
def clamp (x : W) :=
  if 0x7f800000 < x%0x80000000 then limit
  else if 0x80000000 ≤ x then 0 else min x limit

theorem seconds_code :
    seconds.pc = stop ∧ seconds.ok 40 = true ∧
    Dwell.unpack seconds.app = [0x401e17b7,0x1207a687,0x01ca2787,0xf0000753,
      0x87d34601,0x458528d7,0x478d8a93,0x28e797d3,0xe0078553,0xccf000ef] ∧
    cap.ok 4 = true ∧ cap.word = some limit ∧
    (listing seconds).map (·.map Prod.snd) = some [.add 15 0 0x401e1000,.same,.same,
      .same,.add 12 0 0,.same,.add 11 0 1,.add 21 27 1144,.same,.other 10,.call pc_quant] ∧
    site_1074807506.pc = seconds.pc+36 ∧ site_1074807506.pc+4 = forward.watch.pc-6 ∧
    site_1074807506.app = seconds.app.drop 36 := by decide +kernel

theorem under_limit (x : W) : (clamp x).toNat ≤ 0x43700000 := by
  unfold clamp
  split
  · exact Nat.le_refl _
  split
  · decide
  · change (if x ≤ limit then x else limit).toNat ≤ _; split
    · rename_i h;exact UInt32.le_iff_toNat_le.mp h
    · exact Nat.le_refl _

def numer (x : W) := significand (clamp x).toNat
def denom (x : W) := denominator (clamp x).toNat

theorem capped (x : W) : exponent (clamp x).toNat ≤ 134 ∧ numer x ≤ 240*denom x := by
  have hi := under_limit x
  have e : exponent (clamp x).toNat ≤ 134 := by unfold exponent;omega
  refine ⟨e,?_⟩
  unfold numer denom denominator significand
  by_cases top : exponent (clamp x).toNat = 134
  · have n : (clamp x).toNat % 8388608 ≤ 7340032 := by unfold exponent at top;omega
    rw [top,ite_eq_right (by decide), show 2^(150-max 1 134) = 65536 from rfl]
    omega
  · have d : 2^17 ≤ 2^(150-max 1 (exponent (clamp x).toNat)) := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      omega
    split <;> omega

def Ceiling (x seconds : W) :=
  numer x ≤ seconds.toNat*denom x ∧ seconds.toNat*denom x < numer x+denom x ∧
  seconds.toNat ≤ 240

theorem time_rule {r y} (rule : QuantRule r y) (x : W)
    (arg : r 10 = clamp x) (scale : r 11 = 1) (bias : r 12 = 0) : Ceiling x y.2 := by
  have hi := under_limit x
  obtain ⟨e,le⟩ := capped x
  simp only [QuantRule,arg,scale,bias,UInt32.reduceToNat,Nat.mod_eq_of_lt
    (show (clamp x).toNat < 2147483648 by omega),ite_eq_left
    (show (clamp x).toNat < 2147483648 by omega),UInt32.zero_add] at rule
  obtain ⟨lo,t,h,rfl⟩ := rule (by decide) (by decide) (by omega)
  simp only [DownUp,Nat.mul_one] at h
  have upper : t.toNat*denom x < numer x + denom x := h.2.2.2
  refine ⟨h.2.2.1,upper,?_⟩
  change t.toNat ≤ 240
  apply Classical.byContradiction; intro bad
  have v := Nat.mul_le_mul_right (denom x) (show 241 ≤ t.toNat by omega)
  omega
end GlideRV.Bridge.Glue.Flow
