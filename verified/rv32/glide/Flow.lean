import rv32.glide.Score
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

-- Normal, little-endian RAM. Values of floating registers are not part
-- of the integer projection. Keep every store, including floating stores.
inductive Op where
  | load (d b : Nat) (k : W) (size : Nat)
  | put (src b : Nat) (k : W) (size : Nat)
  | floatStore (src b : Nat) (k : W)
  | add (d b : Nat) (k : W)
  | sum (d a b : Nat)
  | other (d : Nat)
  | same
  | jump (pc : W)
  | test (mode a b : Nat) (to : W)
  | call (pc : W)
  | ret
  deriving DecidableEq, Repr

def cj (n : Nat) := sext 12 (n/4096%2*2048 + n/256%2*1024 + n/512%4*256 +
  n/64%2*128 + n/128%2*64 + n/4%2*32 + n/2048%2*16 + n/8%8*2)

def compressed (pc w : W) : Option Op := do
  let n := w.toNat
  let q := n%4
  let f := n/8192
  let d := n/128%32
  let b := n/128%8 + 8
  let r := n/4%8 + 8
  let k := UInt32.ofNat (n/32%2*64 + n/1024%8*8 + n/64%2*4)
  if let some (reg,off) := stackOp w then return .load reg.val 2 off 4
  if n == 0x8082 then return .ret
  if q == 0 then
    if f == 2 then return .load r b k 4
    if f == 6 then return .put r b k 4
    if f == 7 then return .floatStore r b k
    if f == 0 && n/32 != 0 then
      return .add r 2 (UInt32.ofNat (n/128%16*64+n/2048%4*16+n/32%2*8+n/64%2*4))
  if q == 1 && f == 3 && d == 2 then
    let h := n/4096%2*512+n/8%4*128+n/32%2*64+n/4%2*32+n/64%2*16
    guard (h != 0)
    return .add 2 2 (sext 10 h)
  if q == 1 && f == 5 then return .jump (pc+cj n)
  if q == 1 && (f == 6 || f == 7) then
    let h := n/4096%2*256 + n/32%4*64 + n/4%2*32 + n/1024%4*8 + n/8%4*2
    return .test (f-6) b 0 (pc+sext 9 h)
  if q == 2 && f == 3 then return .same -- C.FLWSP
  if q == 2 && f == 6 then
    return .put (n/4%32) 2 (UInt32.ofNat (n/128%4*64+n/512%16*4)) 4
  match ← short w with
  | .mv d a => return .add d.val a.val 0
  | .add d a => return .sum d.val d.val a.val
  | .addi d k => return .add d.val d.val (sext 6 k.val)
  | .li d k => return .add d.val 0 (sext 6 k.val)
  | .lui d k => return .add d.val 0 (sext 6 k.val <<< 12)
  | .andi d _ => return .other (d.val+8)

def wide (pc w : W) : Option Op := do
  let n := w.toNat
  let mode := n/4096%8
  let op := n%128
  if op == 35 && mode < 2 then
    return .put (n/1048576%32) (n/32768%32)
      (sext 12 (n/33554432*32+n/128%32)) (mode+1)
  if op == 3 && (mode == 4 || mode == 5) then
    return .load (n/128%32) (n/32768%32) (sext 12 (n/1048576)) (mode-3)
  if op == 99 && mode != 2 && mode != 3 then
    let k := n/2147483648*4096+n/128%2*2048+n/33554432%64*32+n/256%16*2
    return .test mode (n/32768%32) (n/1048576%32) (pc+sext 13 k)
  if op == 7 && mode == 2 then return .same -- FLW
  if [0x21290553,0xd017f7d3,0x18d7f7d3,0x18f477d3,0x10e7f7d3,0xf00007d3,
      0xf0000753,0x28d787d3,0x28e797d3].contains w then return .same
  if [0xa0f717d3,0xa0e78753,0xa0e787d3,0xa0e797d3,0xe0078553].contains w then return .other (n/128%32)
  match ← decode w with
  | .lw d a k => return .load d.val a.val (sext 12 k.val) 4
  | .sw d a k l => return .put d.val a.val (sext 12 (k.val*32+l.val)) 4
  | .addi d a k => return .add d.val a.val (sext 12 k.val)
  | .lui d k => return .add d.val 0 (UInt32.ofNat (4096*k.val))
  | .add d a b => return .sum d.val a.val b.val
  | .sub d _ _ | .sltu d _ _ | .mul d _ _ | .and d _ _ | .sltiu d _ _ => return .other d.val
  | .jal d a b c e =>
    let dest := pc+jOffset a b c e
    if d.val == 1 then return .call dest
    if d.val == 0 then return .jump dest
    none
  | _ => none

-- Consume the exact bytes. A truncated instruction, unknown form or
-- mismatch of either file view cannot produce a successful listing.
def parse (pc : W) : List UInt8 → Option (List (W × Op))
  | [] => some []
  | l::h::xs => do
    let lo := l.toUInt32 + h.toUInt32*256
    if l.toNat%4 != 3 then
      return (pc,← compressed pc lo) :: (← parse (pc+2) xs)
    match xs with
    | a::b::ys =>
      let w := lo + a.toUInt32*65536 + b.toUInt32*16777216
      return (pc,← wide pc w) :: (← parse (pc+4) ys)
    | _ => none
  | _ => none

def listing (s : Slice) : Option (List (W × Op)) := do
  guard (s.ok s.app.length)
  parse s.pc s.app
-- Two float thresholds are in the data segment. Keep code extraction executable-only.
private def u (b : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut r := 0
  for j in [:n] do r := r+b[i+j]!.toNat*256^j
  return r

elab "dataWord% " address:num : term => do
  let base := address.getNat
  let b ← IO.FS.readBinFile "build/core/glide/p4/panel.ino.elf"
  let mut found := none
  for i in [:u b 44 2] do
    let p := u b 28 4+i*32
    let a := u b (p+8) 4
    let n := u b (p+16) 4
    if u b p 4 == 1 && a < base+4 && base < a+n then
      let off := u b (p+4) 4
      unless found.isNone && a ≤ base && base+4 ≤ a+n && off+n ≤ b.size do
        throwError "invalid data word segment"
      let k := off+(base-a)
      found := some (b.extract k (k+4)).data.toList
  let some x := found | throwError "missing data word"
  return Lean.toExpr x

end GlideRV.Bridge.Glue.Flow
