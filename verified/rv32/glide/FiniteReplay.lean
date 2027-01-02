import rv32.glide.FiniteResult
import rv32.glide.RelayReplay
open P4 GlideRV GlideRV.Bridge GlideRV.Bridge.Glue GlideRV.Bridge.Glue.Flow
namespace FiniteReplay

def platform : Platform := ⟨fun a => (a-Finite.limit.pc).toNat < 4,fun _ => false⟩
def denied : Platform := ⟨fun _ => false,fun _ => false⟩
def initial (x : W) (flags : Nat) : Finite.M :=
  let mem := store32 (fun a => RelayReplay.serial x a) Finite.limit.pc 0x7f7fffff
  let s := (RelayReplay.task mem Finite.entry).setX 1 0x4001e4d2
  ⟨⟨s,⟨fun r => if r == 10 then x else UInt32.ofNat r.val+0x7f800000,decide (16 ≤ flags)⟩⟩,UInt32.ofNat (flags%16)⟩

def check : IO Unit := do
  let stdin ← IO.getStdin
  let mut rows := 0
  let mut traces := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [x,y] := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "finite reference malformed")
    for flag in [:32] do
      let m := initial (UInt32.ofNat x) flag
      let some t := Finite.run platform Finite.image 7 m | throw (IO.userError "finite helper trap")
      unless t.base.cpu.x 10 == UInt32.ofNat y && t.base.cpu.pc == 0x4001e4d2 &&
          t.base.fp.reg 10 == (UInt32.ofNat x &&& 0x7fffffff) && t.base.fp.reg 15 == 0x7f7fffff &&
          t.base.fp.invalid == m.base.fp.invalid && t.low == m.low &&
          t.base.cpu.x 15 == UInt32.ofNat flag do
        throw (IO.userError s!"finite helper disagreement {x} {flag}")
      if rows < 2 then
        for r in [:32] do
          let reg : Fin 32 := ⟨r%32,Nat.mod_lt _ (by decide)⟩
          if !([10,14,15].contains r) && t.base.cpu.x reg != m.base.cpu.x reg then
            throw (IO.userError "integer register changed")
          if !([10,15].contains r) && t.base.fp.reg reg != m.base.fp.reg reg then
            throw (IO.userError "float register changed")
        unless (Finite.run denied Finite.image 7 m).isNone do
          throw (IO.userError "denied literal read accepted")
      traces := traces+1
    rows := rows+1
  unless rows == 4120 && traces == 131840 do throw (IO.userError "finite trace count")
  IO.println s!"{rows} host finite classifications, {traces} linked helper and all fflags cases, 64 denied literal reads passed"

end FiniteReplay
def main := FiniteReplay.check
