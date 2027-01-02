import rv32.glide.WorkerScoreEnd
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerScore
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

-- The arithmetic scale is exactly 2000 score units per foot. These
-- witnesses show loss at the two strict range boundaries in the original
-- binary32 conversion pipeline. Classification requirements must decide
-- whether to test the encoded score or its rounded presentation.
def exactAbove (score : W) (feet : Int) : Prop :=
  (score.toNat : Int)-2000000000 > feet*2000

theorem lower_boundary : exactAbove 1820000001 (-90000) ∧
    feetOf 1820000001 = 0xc7afc800 := by
  unfold exactAbove
  decide +kernel

theorem upper_boundary : exactAbove 2400000001 200000 ∧
    feetOf 2400000001 = 0x48435000 := by
  unfold exactAbove
  decide +kernel

end GlideRV.Bridge.Glue.Flow.WorkerScore
