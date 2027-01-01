import rv32.glide.Stream
open P4
namespace GlideRV
open GlideRV.Stream
def div (d a b : Nat) : Op := ⟨.div,d,a,b⟩
def rem (d a b : Nat) : Op := ⟨.rem,d,a,b⟩

-- Raw binary32, ticks per unit, unsigned zero point. Compute exact lower
-- and upper integer endpoints. Splitting the significand at six bits keeps
-- both products inside RV32 even at 10000 ticks/unit.
def quant : body :=
  li 5 2147483648 ++ [div 13 10 5,rem 10 10 5] ++
  li 5 8388608 ++ [div 14 10 5,rem 15 10 5,plus 15 15 5] ++
  li 5 64 ++ [div 6 15 5,mul 6 6 11,rem 7 15 5,mul 7 7 11,
     div 28 7 5,plus 6 6 28,rem 7 7 5] ++
  li 5 144 ++ [sub 5 5 14] ++ li 28 1 ++
  [⟨.shl,5,28,5⟩,div 29 6 5,rem 6 6 5,plus 6 6 7,lt 6 0 6,plus 6 29 6] ++
  li 5 112 ++ [lt 5 5 14,mul 29 29 5,lt 10 0 10] ++
  choose 6 7 5 6 10 ++
  [plus 7 29 6,mul 7 7 13,plus 10 12 29,sub 10 10 7,plus 11 12 6,sub 11 11 7]

-- The pair is ordered before the signed result is rebased modulo 2^32.
def endpoints (lo hi sign bias : W) :=
  (bias+lo-(lo+hi)*sign,bias+hi-(lo+hi)*sign)

def rounded (a k : W) :=
  let e := a / 8388608
  let m := a % 8388608 + 8388608
  let u := m%64*k
  let q := m/64*k+u/64
  let den := (1 : W) <<< ((144-e)%32)
  let lo := quotient q den
  let hi := lo+bit 0 (remainder q den+u%64)
  (lo*bit 112 e, bit 0 a+(hi-bit 0 a)*bit 112 e)

def outputs (a k b : W) :=
  let pair := rounded (a%2147483648) k
  endpoints pair.1 pair.2 (a/2147483648) b
end GlideRV
