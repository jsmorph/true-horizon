import rv32.glide.Stream
open P4
namespace GlideRV

-- end is exclusive, step is positive. Two independent caps prevent crossing
-- the end or exceeding the loss budget, including for an empty scan.
def plan : body :=
  [⟨.addi,10,10,4095⟩,⟨.div,10,10,11⟩] ++ li 5 750000000 ++
  [⟨.div,5,5,12⟩,⟨.div,5,5,11⟩] ++ Stream.cap 10 10 5 6 7

def extra : List (String × body) := [("plan",plan)]
end GlideRV
