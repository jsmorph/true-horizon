import vsim.selection.proof.Decision
open P4 GlideRV
namespace VSIM.Selection
set_option maxHeartbeats 5000000

def bitAt (w : W) (i : Nat) := w.toNat.testBit i

theorem split_or (a b : W) (i : Nat) : bitAt (a ||| b) i = (bitAt a i || bitAt b i) := by
  simp [bitAt,Nat.testBit_or]
theorem scaled (b : Bool) (w : W) (i : Nat) :
    bitAt (flag b * w) i = (b && w.toNat.testBit i) := by
  cases b <;> simp [bitAt,flag]
theorem first (b : Bool) (i : Nat) : bitAt (flag b) i = (b && Nat.testBit 1 i) := by
  cases b <;> simp [bitAt,flag]

def decodeReasons (w : W) : List Bool :=
  [bitAt w 0,bitAt w 1,bitAt w 2,bitAt w 3,bitAt w 4,bitAt w 5,
   bitAt w 6,bitAt w 7,bitAt w 8,bitAt w 9,bitAt w 10,bitAt w 11,
   bitAt w 12,bitAt w 13,bitAt w 14,bitAt w 15,bitAt w 16,bitAt w 17]

theorem diagnosis {x y} (step : StepRule x y) :
    decodeReasons (y 1) =
    [lock x,missed x,!trained x 0,!trained x 1,!narrow x 0,!narrow x 1,far x,uncertain x,
     unresolved x,waiting x,basis x == 2,basis x == 3,!dep x 0,!dep x 1,!dep x 3,!dep x 4,
     mode x 0 == 2 && !dep x 2,mode x 1 == 2 && !dep x 5] := by
  have e : y 1 = reasons x := field step 1 (by decide)
  rw [e]
  simp [decodeReasons,reasons,split_or,scaled,first,Nat.testBit]
end VSIM.Selection
