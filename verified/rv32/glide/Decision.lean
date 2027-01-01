import rv32.glide.Quant
namespace GlideRV
open GlideRV.Stream

-- Sixteenths of a foot, zero at 1,600,000. The incumbent gets 250 ft
-- within its reachability class. The most significant digits are ordered
-- by raw reachability, 500 ft band, surface rank and runway length rank.
def priority : body :=
  li 5 4000 ++ [mul 5 5 13,plus 5 10 5] ++ li 6 1600000 ++
  [lt 6 10 6] ++ rev 6 ++ li 7 1608000 ++ [lt 7 5 7] ++
  li 28 1616000 ++ [lt 28 5 28,plus 7 7 28] ++
  li 28 1624000 ++ [lt 28 5 28,plus 7 7 28] ++
  li 28 3 ++ [sub 7 28 7] ++ li 28 12 ++ [mul 7 7 28] ++ li 28 4 ++
  [mul 28 11 28,plus 7 7 28,plus 7 7 12,⟨.addi,7,7,1⟩,mul 6 6 7] ++
  li 7 5000000 ++ [mul 6 6 7,plus 6 6 5,⟨.addi,6,6,1⟩,mul 10 6 14]

-- One-based positions. Zero is absent. A strict comparison preserves ties.
def bestScan : Loop :=
  ⟨[mv 10 0,mv 11 0,mv 12 0],
   [⟨.addi,12,12,1⟩,lt 5 11 31] ++ choose 10 6 5 12 10 ++ choose 11 6 5 31 11,[]⟩

-- Best, incumbent, respective raw levels, rival index, since, now.
-- Return selected index and timer command (0 clear, 1 keep, 2 start).
def same (d a b tmp : Nat) := [sub tmp a b, lt d 0 tmp] ++ rev d
def settleChoice : body :=
  [lt 5 0 10,lt 6 0 11,mul 5 5 6,sub 6 10 11,lt 6 0 6,mul 5 5 6] ++
  li 6 1600000 ++ [lt 7 13 6,lt 6 12 6] ++ rev 6 ++
  [mul 7 7 6] ++ rev 7 ++ [mul 5 5 7] ++ same 6 10 14 7 ++
  [sub 7 16 15] ++ li 28 3000 ++ [lt 7 7 28] ++ rev 7 ++
  [mul 7 7 6] ++ rev 7 ++ [mul 5 5 7] ++ choose 10 7 5 11 10 ++
  li 7 2 ++ [sub 7 7 6,mul 11 7 5]

-- The first two bits encode active and timing as 2*active+timing.
-- Bit two in the returned value reports a rising edge, once only.
-- Arguments are state, set, clear, delay on, delay off, since and now.
def hold : body :=
  li 5 2 ++ [div 6 10 5,rem 7 10 5] ++
  choose 11 28 6 12 11 ++ choose 13 28 6 14 13 ++
  [sub 28 16 15,lt 28 28 13] ++ rev 28 ++
  [mul 28 28 7,mul 28 28 11] ++ rev 7 ++ [mul 7 7 11] ++
  choose 15 29 7 16 15 ++ [mv 7 6] ++ rev 7 ++
  [mul 29 7 28] ++ choose 10 30 28 7 6 ++
  [mul 10 10 5,sub 11 11 28,plus 10 10 11,mul 29 29 5,mul 29 29 5,
    plus 10 10 29,mv 11 15]

-- Smoothed and last margins, rate code, current margin, clamped dt.
-- Trend uses 1/64 ft/s, zero at 65536. Divide before multiplying to
-- preserve every bit of a large excursion in the three-second filter.
def filterStep : body :=
  li 5 3000 ++ cap 6 14 5 7 28 ++ [sub 7 5 6,div 28 10 5,mul 28 28 7,
    div 29 13 5,mul 29 29 6,plus 28 28 29,rem 29 10 5,mul 29 29 7,rem 30 13 5,
    mul 30 30 6,plus 29 29 30,lt 30 10 13] ++ li 7 2999 ++
  [mul 30 7 30,plus 29 29 30,div 29 29 5,plus 10 28 29] ++
  li 5 15000 ++ [sub 6 5 14,mul 6 12 6] ++ li 7 65536 ++
  [mul 7 14 7,plus 6 6 7] ++ li 7 7500 ++ [plus 6 6 7,div 6 6 5] ++
  li 5 15 ++ [mul 6 6 5] ++ li 7 4 ++
  [mul 13 13 7,mul 11 11 7,plus 6 6 13,⟨.addi,6,6,7⟩,lt 7 11 6,sub 6 6 11,
    mul 6 6 7,div 6 6 5] ++ li 5 131072 ++ cap 11 6 5 7 28

-- Return the set and clear conditions for the shrinking latch. The
-- caller passes the already updated short latch and seconds (capped at 240).
def projection : body :=
  li 5 4 ++ [mul 5 10 5,mul 6 11 12,plus 5 5 6] ++
  li 6 65536 ++ [mul 6 6 12] ++ li 7 6400000 ++ [plus 6 6 7] ++
  li 7 1600000 ++ [lt 10 10 7] ++ rev 10 ++
  li 7 65472 ++ [lt 11 11 7,mul 10 10 11] ++ rev 13 ++
  [mul 10 10 13,lt 7 5 6,mul 10 10 7] ++
  li 7 19200 ++ [plus 6 6 7,lt 11 5 6] ++ rev 11

-- Current filtered margin, short and shrinking latch return codes.
def alert : body :=
  li 5 2 ++ [lt 6 11 5,lt 7 12 5,mul 6 6 7] ++ li 7 1604800 ++
  [lt 10 10 7] ++ rev 10 ++ [mul 10 10 6] ++ rev 10 ++
  li 6 3 ++ [lt 11 6 11,lt 12 6 12] ++ choose 11 7 11 5 12

-- The panel acquires at 100 ft and retains at zero. Watch uses the
-- zero threshold for set and the 200 ft threshold for clear.
def thresholds : body :=
  li 5 1601600 ++ li 6 1600000 ++ choose 5 7 11 6 5 ++ li 6 1603200 ++
  [lt 11 10 6,lt 10 10 5] ++ rev 10 ++ rev 11

-- One word per 1/2000 ft. One level per 1/16 ft. Conversion of a
-- margin and reconstruction of a filtered level are independent.
def levels : body :=
  li 5 1800000000 ++ li 6 125 ++ [sub 10 10 5,div 10 10 6,mul 11 11 6,plus 11 11 5]

-- Dot products are signed 32-bit. Headwind occupies the high half,
-- tailwind the low half. The second result is crosswind magnitude.
def resolve : body :=
  li 5 2147483648 ++ li 6 9999 ++ li 7 10000 ++
  [lt 28 10 5,sub 29 0 10,plus 29 29 6,div 29 29 7,div 10 10 7] ++
  li 30 65536 ++ [mul 29 29 30] ++ choose 10 30 28 10 29 ++
  [lt 28 11 5,sub 29 0 11] ++ choose 11 30 28 11 29 ++
  [plus 11 11 6,div 11 11 7]

-- Last level zero is reserved for a reset watch. Give the first
-- observation full weight and zero delta in the trend equation.
def pace : body :=
  [sub 5 10 11] ++ li 6 5000 ++ cap 7 5 6 28 29 ++ li 6 200 ++
  [lt 29 7 6] ++ choose 7 28 29 6 7 ++ li 6 3000 ++ [lt 5 0 12] ++
  choose 10 28 5 7 6 ++ choose 11 28 5 12 13

def decisions : List (String × body) :=
  [("priority",priority),("settleChoice",settleChoice),("hold",hold),
   ("filterStep",filterStep),("projection",projection),("alert",alert),("thresholds",thresholds),
   ("levels",levels),("resolve",resolve),("pace",pace)]
end GlideRV
