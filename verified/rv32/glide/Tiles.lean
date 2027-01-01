import rv32.glide.Quant
open GlideRV.Stream
namespace GlideRV

-- Exclusive radial cutoff. A sample at exactly the floor is admissible.
def horizonEnd : body :=
  li 5 6513600 ++ [lt 6 10 5,sub 10 10 5] ++ li 5 10 ++
  [mul 10 10 5,div 10 10 11] ++ rev 6 ++ [mul 10 10 6,⟨.addi,10,10,1⟩] ++
  li 5 80000 ++ cap 10 10 5 6 7

-- Origin row/column, biased floor offsets, longitudinal period.
-- Valid top rows have a southern neighbour. Longitude wraps at the seam.
def cell : body :=
  li 5 65536 ++ [plus 10 10 12,sub 10 10 5,rem 5 5 14,plus 11 11 13,
    plus 11 11 14,sub 11 11 5,rem 11 11 14] ++ li 5 2 ++
  [div 5 14 5,lt 5 10 5,⟨.addi,6,0,4095⟩] ++ choose 10 7 5 10 6

-- Cell row, column, period, corner 0=NW 1=NE 2=SW 3=SE.
-- Return chunk row and column packed above the 16-bit row-major offset.
def vertex : body :=
  li 5 2 ++ [div 6 13 5,plus 10 10 6,rem 6 13 5,plus 11 11 6,rem 11 11 12] ++
  li 5 256 ++ [div 6 10 5,div 7 11 5,rem 10 10 5,rem 11 11 5,mul 10 10 5,
    plus 11 11 10] ++ li 5 65536 ++ [mul 6 6 5,plus 10 6 7]

def higher (d a b : Nat) := [lt 5 a b] ++ choose d 6 5 b a
-- Terrain codes are signed metre samples plus 32768, with low bit water.
-- Code 65536 indicates missing coverage. 125000/381 centifeet per metre.
def peak : body :=
  higher 10 10 11 ++ higher 10 10 12 ++ higher 10 10 13 ++
  li 5 2 ++ [div 10 10 5,mul 11 10 5] ++
  li 5 12956 ++ [sub 10 11 5] ++ li 6 52580 ++ [lt 6 10 6] ++
  li 5 328 ++ [mul 7 10 5] ++ li 5 32 ++ [mul 10 10 5,⟨.addi,10,10,380⟩] ++
  li 5 381 ++ [div 10 10 5,plus 10 10 7] ++ li 5 53600 ++
  [plus 10 10 5] ++ li 5 20000001 ++ choose 10 7 6 10 5

def tiles : List (String × body) := [("quant",quant),("horizonEnd",horizonEnd),
  ("cell",cell),("vertex",vertex),("peak",peak)]
end GlideRV
