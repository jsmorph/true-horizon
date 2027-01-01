import rv32.glide.Quant
namespace GlideRV
open GlideRV.Stream

-- Round |f|*k to nearest, ties away from zero, by taking the lower
-- endpoint at twice the magnitude. Tiny subnormals stay below half.
def nearest : body :=
  li 5 2147483648 ++ [div 31 10 5,rem 10 10 5] ++ li 5 8388608 ++
  [plus 10 10 5] ++ li 12 0 ++ quant ++
  li 5 2 ++ [⟨.addi,10,10,1⟩,div 10 10 5,mul 6 31 10,sub 10 10 6,sub 10 10 6]

-- Bisect [0,4096) exactly twelve times. x5 holds the nonnegative
-- radicand. x10 is the lower endpoint and x6 is the interval width.
def rootInit : body :=
  [lt 5 11 10,mul 6 10 10,mul 7 11 11,sub 6 6 7,mul 5 6 5] ++
  li 10 0 ++ li 6 4096 ++ li 7 2

def rootStep : body :=
  [div 6 6 7,plus 28 10 6,mul 29 28 28,lt 30 5 29,mul 30 30 6,sub 10 28 30]

def bisect : Nat → body
  | 0 => []
  | n+1 => rootStep ++ bisect n

def forward : body := rootInit ++ bisect 12

def permit : body :=
  li 5 50001 ++ li 6 20000001 ++ [lt 5 11 5,lt 6 10 6,lt 7 0 11,mul 10 5 6,mul 10 10 7]

def numerics : List (String × body) := [("nearest",nearest),("forward",forward),("permit",permit)]
end GlideRV
