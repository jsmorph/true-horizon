import rv32.glide.ClampBridge
open P4
namespace GlideRV.Bridge.Glue.Flow.Span
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

-- Forms occurring between alternate writeback and the time conversion.
abbrev R := Fin 32
inductive Test where
  | eq | ne | lt | ge | geu
  deriving DecidableEq
inductive Expr where
  | inc (a : R) (k : W)
  | add (a b : R)
  | sub (a b : R)
  | mul (a b : R)
  | mask (a b : R)
  | sltu (a b : R)
  | sltiu (a : R) (k : W)
  | read (a : R) (k : W) (size : Nat)
  | le (a b : R)
  deriving DecidableEq
inductive Action where
  | assign (d : R) (x : Expr)
  | put (v a : R) (k : W) (size : Nat)
  | flw (d a : R) (k : W)
  | move (d a : R)
  | call (dest : W)
  | branch (mode : Test) (a b : R) (dest : W)
  | jump (dest : W)
  deriving DecidableEq

def full (pc : W) : Instr → Option Action
  | .lui d k => some (.assign d (.inc 0 (UInt32.ofNat (k.val*4096))))
  | .addi d a k => some (.assign d (.inc a (sext 12 k.val)))
  | .sltiu d a k => some (.assign d (.sltiu a (sext 12 k.val)))
  | .mul d a b => some (.assign d (.mul a b))
  | .sub d a b => some (.assign d (.sub a b))
  | .sltu d a b => some (.assign d (.sltu a b))
  | .and d a b => some (.assign d (.mask a b))
  | .lw d a k => some (.assign d (.read a (sext 12 k.val) 4))
  | .sw v a h l => some (.put v a (sext 12 (h.val*32+l.val)) 4)
  | .beq a b i j k l => some (.branch .eq a b (pc+bOffset i j k l))
  | .bne a b i j k l => some (.branch .ne a b (pc+bOffset i j k l))
  | .blt a b i j k l => some (.branch .lt a b (pc+bOffset i j k l))
  | .bge a b i j k l => some (.branch .ge a b (pc+bOffset i j k l))
  | .bgeu a b i j k l => some (.branch .geu a b (pc+bOffset i j k l))
  | .jal d i j k l => if d == 1 then some (.call (pc+jOffset i j k l)) else none
  | _ => none

def parse (pc w : W) : Option Action := do
  let n := w.toNat
  let d := P4.field 32 (n/128)
  let a := P4.field 32 (n/32768)
  let b := P4.field 32 (n/1048576)
  let k := sext 12 (n/1048576)
  if n%4 == 3 then
    if n%128 == 83 && n/33554432 == 80 && n/4096%8 == 0 then return .assign d (.le a b)
    if n%128 == 83 && n/1048576 == 3840 && n/4096%8 == 0 then return .move d a
    if n%128 == 7 && n/4096%8 == 2 then return .flw d a k
    if n%128 == 3 && n/4096%8 == 4 then return .assign d (.read a k 1)
    if n%128 == 3 && n/4096%8 == 5 then return .assign d (.read a k 2)
    if n%128 == 35 && n/4096%8 == 0 then return .put b a (sext 12 (n/33554432*32+d.val)) 1
    full pc (← decode w)
  else
    guard (n < 65536)
    if n%4 == 0 then
      let r := P4.field 32 (n/4%8+8)
      let base := P4.field 32 (n/128%8+8)
      let off := UInt32.ofNat (n/32%2*64+n/1024%8*8+n/64%2*4)
      if n/8192 == 2 then return .assign r (.read base off 4)
      if n/8192 == 6 then return .put r base off 4
    if n%4 == 1 && n/8192 == 5 then return .jump (pc+cj n)
    if n%4 == 2 && n/8192 == 6 then
      return .put (P4.field 32 (n/4)) 2 (UInt32.ofNat (n/128%4*64+n/512%16*4)) 4
    if let some (r,off) := stackOp w then return .assign r (.read 2 off 4)
    match ← short w with
    | .mv r v => return .assign r (.inc v 0)
    | .li r i => return .assign r (.inc 0 (sext 6 i.val))
    | .lui r i => return .assign r (.inc 0 (sext 6 i.val * 4096))
    | .add r v => return .assign r (.add r v)
    | .addi r i => return .assign r (.inc r (sext 6 i.val))
    | _ => none

def width (w : W) : W := if w%4 = 3 then 4 else 2

def parts (b : Block) := do
  let slice ← b.bytes
  Geo.splitWords b.first slice.app

def raw := (blocks.mapM parts).map List.flatten
def words := raw.getD []
def image : Code := fun pc => words.lookup pc
def Installed (c : Code) := ∀ pc w, (pc,w) ∈ words → c pc = some w

def instructions := words.mapM fun row => parse row.1 row.2

end GlideRV.Bridge.Glue.Flow.Span
