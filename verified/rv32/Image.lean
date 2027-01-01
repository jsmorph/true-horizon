import Lean
import rv32.Boundary
open LeanExe.RV32
namespace Dwell

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option Elab.async false

-- Read the app again here. The Python generator supplies proposed locations
-- and instruction lemmas. It cannot substitute a different instruction list.
private def le (b : ByteArray) (atByte n : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [:n] do
    v := v + b[atByte+i]!.toNat * 256^i
  return v

def extractAt (elf : Bool) (base size : Nat) : IO (List UInt8) := do
  let backend := if (← IO.getEnv "GLIDE_P4") == some "1" then "glide" else "dwell"
  let b ← IO.FS.readBinFile ("build/core/" ++ backend ++ "/p4/panel.ino." ++
    (if elf then "elf" else "bin"))
  let mut pos := if elf then le b 28 4 else 24
  let count := if elf then le b 44 2 else le b 1 1
  let mut found := none
  for _ in [:count] do
    let off := if elf then le b (pos+4) 4 else pos+8
    let addr := if elf then le b (pos+8) 4 else le b pos 4
    let len := if elf then le b (pos+16) 4 else le b (pos+4) 4
    if (!elf || (le b pos 4 == 1 && le b (pos+24) 4 % 2 == 1)) &&
        addr < base+size && base < addr+len then
      unless found.isNone && addr ≤ base && base+size ≤ addr+len && off+len ≤ b.size do
        throw (IO.userError "Invalid code segment")
      let i := off + (base-addr)
      found := some (b.extract i (i+size)).data.toList
    pos := if elf then pos + le b 42 2 else off+len
  let some bytes := found | throw (IO.userError "No code segment")
  return bytes

elab "esp_bytes%" : term => do return Lean.toExpr (← extractAt false functionPC.toNat (66*4))
elab "elf_bytes%" : term => do return Lean.toExpr (← extractAt true functionPC.toNat (66*4))

def appBytes : List UInt8 := esp_bytes%
def elfBytes : List UInt8 := elf_bytes%

def unpack : List UInt8 → List UInt32
  | a :: b :: c :: d :: more =>
    UInt32.ofNat (a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat) :: unpack more
  | _ => []

def fetch (ws : List UInt32) : Code := fun pc =>
  if entry ≤ pc ∧ pc % 4 = 0 then ws[(pc.toNat - entry.toNat) / 4]? else none

theorem exact_image :
    appBytes = elfBytes ∧ appBytes.length = 264 ∧
    functionPC % 4 = 0 ∧ entry = functionPC + 52 ∧
    Executes ((unpack appBytes).take 13) (fetch ((unpack appBytes).drop 13)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have a : (unpack appBytes).take 13 = prologue := by decide +kernel
  have b : (unpack appBytes).drop 13 = words := by decide +kernel
  rw [a, b]
  exact verified

#print axioms exact_image
open Lean in
run_cmd do
  for ax in ← collectAxioms ``exact_image do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in exact_image"

end Dwell
