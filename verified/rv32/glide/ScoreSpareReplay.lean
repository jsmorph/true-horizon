import rv32.glide.ScoreSpare
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue GlideRV.Bridge.Glue.Flow
namespace ScoreSpareReplay

def sp : W := 0x8000
def ptr : W := sp+492
def field : W := ptr-12
def platform : Platform := ⟨fun a => (a-sp).toNat < 160 || (a-ptr).toNat < 16 ||
  [WorkerScore.twoThousand.pc,WorkerScore.thousand.pc,WorkerScore.absent.pc].any (fun k => (a-k).toNat < 4),
  fun _ => false⟩

def initial (x y : W) : WorkerScore.M :=
  let mem := store32 (store32 (store32 (store32 (store32 (fun a => (a*131).toUInt8)
    WorkerScore.twoThousand.pc 0x44fa0000) WorkerScore.thousand.pc 0x447a0000)
    WorkerScore.absent.pc 0xc7c34f80) (sp+104) x) (sp+108) y
  let mem := store32 (store32 mem (sp+152) field) (sp+156) SpareReturn.back.pc
  let s : State := {
    pc := WorkerScore.entry
    mem := mem
    reads := 0
    trace := []
    regs := fun r => if r.val == 1 then sp else if r.val == 8 then ptr else if r.val == 19 then 0x401e1000 else 0xa5c33ca5}
  ⟨s,⟨fun _ => 0xff800001,false⟩⟩

def check : IO Unit := do
  let stdin ← IO.getStdin
  let mut count := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [x,y,c,f,d,g] := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bad score reference row")
    let score := UInt32.ofNat x
    let atWord := UInt32.ofNat y
    let s := initial score atWord
    unless FP32.fromInt ((x : Int)-2000000000) == UInt32.ofNat c do
      throw (IO.userError "signed binary32 conversion reference mismatch")
    let t ← if score == 0 then
      match WorkerScore.run platform WorkerScore.image 13 s with
      | some r => pure r
      | none => throw (IO.userError "zero score trap")
    else do
      let some a := WorkerScore.run platform WorkerScore.image 10 s
        | throw (IO.userError "score call trap")
      unless a.cpu.pc == WorkerScore.rom && a.cpu.x 1 == WorkerScore.returnPC &&
          ScoreABI.signedPair (a.cpu.x 10) (a.cpu.x 11) == (x : Int)-2000000000 &&
          a.cpu.x 18 == atWord && a.cpu.x 8 == score && a.cpu.x 9 == ptr do
        throw (IO.userError "incorrect score ABI arguments")
      let b : WorkerScore.M := ⟨{a.cpu with pc := WorkerScore.returnPC},Clamp.put a.fp 10 (UInt32.ofNat c)⟩
      let some r := WorkerScore.run platform WorkerScore.image 13 b
        | throw (IO.userError "score return trap")
      pure r
    unless t.cpu.pc == WorkerScore.exit && t.cpu.x 2 == sp && t.cpu.x 9 == ptr &&
        load32 t.cpu.mem (ptr+12) == score && t.fp.reg 10 == UInt32.ofNat f &&
        t.fp.reg 15 == UInt32.ofNat d && t.cpu.x 15 == UInt32.ofNat g do
      throw (IO.userError s!"score output disagreement {x} {y}")
    for j in [:12] do
      unless t.cpu.mem (ptr+UInt32.ofNat j) == s.cpu.mem (ptr+UInt32.ofNat j) do
        throw (IO.userError "score wrote outside its word")
    let some u := SpareReturn.run platform SpareReturn.image 13 t
      | throw (IO.userError "spare return trap")
    let some b := SpareReturn.backTick (fun pc => if pc == SpareReturn.back.pc then SpareReturn.backWord else none) u
      | throw (IO.userError "spare continuation trap")
    let some a := PathCall.run PathCall.image 4 b | throw (IO.userError "spare next call trap")
    unless u.cpu.pc == SpareReturn.back.pc && u.cpu.x 10 == ptr && u.cpu.x 2 == sp+160 &&
        u.cpu.x 8 == field && load32 u.cpu.mem ptr == UInt32.ofNat f &&
        load32 u.cpu.mem (ptr+4) == UInt32.ofNat d && u.cpu.mem (ptr+8) == (UInt32.ofNat g).toUInt8 &&
        load32 u.cpu.mem (ptr+12) == score && a.cpu.x 8 == field &&
        a.cpu.pc == PathCall.target && a.cpu.x 2 == sp+160 && a.cpu.x 10 == sp+188 &&
        a.cpu.x 1 == WorkerTime.entry do
      throw (IO.userError s!"spare result / second path call mismatch {x} {y}")
    for (reg,off) in [(9,148),(19,140)] do
      unless u.cpu.x reg == load32 s.cpu.mem (sp+off) do
        throw (IO.userError "spare integer restore mismatch")
    for (reg,off) in [(8,124),(9,120),(18,116)] do
      unless u.fp.reg reg == load32 s.cpu.mem (sp+off) do
        throw (IO.userError "spare FP restore mismatch")
    for j in [9:12] do
      unless u.cpu.mem (ptr+UInt32.ofNat j) == s.cpu.mem (ptr+UInt32.ofNat j) do
        throw (IO.userError "spare padding changed")
    if count < 2 then
      for (addr,n) in [(sp+156,4),(sp+152,4),(ptr,4),(ptr+4,4),(ptr+8,1),
          (sp+140,4),(sp+124,4),(sp+120,4),(sp+116,4),(sp+148,4)] do
        let denied : Platform := ⟨fun a => platform.normal a && !((a-addr).toNat < n),fun _ => false⟩
        unless (SpareReturn.run denied SpareReturn.image 13 t).isNone do
          throw (IO.userError "spare denied access accepted")
    count := count+1
  unless count == 4496 do throw (IO.userError "score corpus length")
  IO.println s!"{count} linked score-to-Spare-return/next-path traces against signed conversion references; 20 denied access cases passed"

end ScoreSpareReplay

def main := ScoreSpareReplay.check
