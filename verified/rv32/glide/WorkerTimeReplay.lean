import rv32.glide.WorkerTimeEnd
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue
open GlideRV.Bridge.Glue.Flow
namespace WorkerTimeReplay

def sp : W := 0x1000
def dest : W := 0x2000
def memory (g : W) : Bytes :=
  store32 (store32 (store32 (store32 (store32 (store32
    (fun _ => 0xa5) WorkerTime.ten.pc 0x41200000) WorkerTime.one.pc 0x3f800000)
    WorkerTime.hour.pc 0x45610000) WorkerTime.infinity.pc 0x7f800000) (sp+72) g) (sp+204) 0x40105000

def initial (dist g : W) (invalid : Bool) : WorkerTime.M :=
  ⟨{pc := WorkerTime.entry,regs := fun i => if i.val == 1 then sp else if i.val == 7 then dest else 0xdeadbeef,
    mem := memory g,reads := 0,trace := []},
    ⟨fun i => if i == 8 then dist else 0xff800001, invalid⟩⟩

def ram : Platform := ⟨fun a => (a-sp).toNat < 208 || (a-dest).toNat < 40 ||
    [WorkerTime.ten.pc, WorkerTime.one.pc, WorkerTime.hour.pc, WorkerTime.infinity.pc].any (fun k => (a-k).toNat < 4),
    fun _ => false⟩

def check : IO Unit := do
  let stdin ← IO.getStdin
  let mut n := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [a,b,c,m,d,t] := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bad worker time corpus")
    let x := UInt32.ofNat a
    let y := UInt32.ofNat b
    unless FP32.fromNat x.toNat == UInt32.ofNat c &&
           FP32.product x y == UInt32.ofNat m &&
           FP32.quotient x y == UInt32.ofNat d do
      throw (IO.userError s!"binary32 reference mismatch {a} {b}")
    let cost := if b > 10 then 15 else 14
    for invalid in [false,true] do
      let s := initial x y invalid
      let some v := WorkerTime.run ram WorkerTime.image cost s
        | throw (IO.userError "worker time trap")
      unless v.cpu.pc == WorkerTime.exit && v.cpu.x 1 == 0x40105000 &&
          v.cpu.x 2 == sp && v.cpu.x 8 == dest && v.fp.reg 15 == UInt32.ofNat t &&
          load32 v.cpu.mem (dest+28) == UInt32.ofNat t &&
          v.cpu.reads == 0 && v.cpu.trace.isEmpty do
        throw (IO.userError s!"linked worker time reference mismatch {a} {b}")
      for j in [:40] do
        let loc := dest+UInt32.ofNat j
        let expected := store32 s.cpu.mem (dest+28) (UInt32.ofNat t)
        unless expected loc == v.cpu.mem loc do throw (IO.userError "worker field corruption")
      if n < 41 then
        -- Every input and output byte is covered by a normal-memory check.
        for loc in [sp+75,sp+207,dest+31,WorkerTime.ten.pc+1,WorkerTime.one.pc+2,
          if b > 10 then WorkerTime.hour.pc+3 else WorkerTime.infinity.pc+3] do
          let denied := {ram with normal := fun a => ram.normal a && a != loc}
          unless (WorkerTime.run denied WorkerTime.image cost s).isNone do
            throw (IO.userError "denied data access")
    n := n+1
  unless n == 5777 do throw (IO.userError "worker time corpus length")
  IO.println "5777 binary32 reference rows and 11554 linked worker time traces passed"

end WorkerTimeReplay

def main := WorkerTimeReplay.check
