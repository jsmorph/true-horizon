import rv32.glide.Target
import rv32.glide.Admission
namespace GlideRV.Bridge
set_option maxHeartbeats 1400000

-- Rounded to the nearest integer grid index, with ties going to an
-- even index. Use both inequalities to avoid truncated subtraction.
def RoundIndex (num den i : Nat) :=
  2*num ≤ 2*i*den + den ∧ 2*i*den ≤ 2*num + den ∧
  ((2*num = 2*i*den + den ∨ 2*i*den = 2*num + den) → i%2 = 0)

-- Local binary32 spacing is 16 around 180,000,000 and 1/128 around
-- 90,000. Represent magnitudes, so the strict screen check on a negative
-- display value is feet128 < 90000*128. This is conditional on the two
-- nearest-even conversions. The floating-point instructions are external.
def DisplayAtLimit (score : W) (feet128 : Nat) :=
  ∃ idx : Nat, RoundIndex (2000000000-score.toNat) 16 idx ∧
    RoundIndex (idx*16*128) 2000 feet128

theorem screen_edge (score : W)
    (lo : 1820000000 < score.toNat) (hi : score.toNat ≤ 1820000010) :
    Fill.gate 65535 ⟨0,score,2,3⟩ = 1 ∧ Target.mask score 45 = 1 ∧
    (∃ d, DisplayAtLimit score d) ∧
    ∀ d, DisplayAtLimit score d →
      (d = 90000*128 ↔ score.toNat ≤ 1820000008) ∧
      (d < 90000*128 ↔ 1820000009 ≤ score.toNat) := by
  rw [Fill.gate_rule,Target.check]
  refine ⟨ite_eq_left ?_,ite_eq_left ?_,?_,?_⟩
  · simp only [Fill.Allowed,UInt32.reduceToNat];exact ⟨by decide,by decide,lo,by omega,by decide,by decide⟩
  · exact ⟨by omega,by omega,by decide⟩
  · by_cases first : score.toNat ≤ 1820000008
    · exact ⟨11520000,11250000,by unfold RoundIndex;omega,by unfold RoundIndex;decide +kernel⟩
    · exact ⟨11519999,11249999,by unfold RoundIndex;omega,by unfold RoundIndex;decide +kernel⟩
  · rintro d ⟨i,number,feet⟩
    unfold RoundIndex at number feet
    omega
end GlideRV.Bridge
