import checks.Better
import DirectX86.ImageCheck
import DirectX86.PackedImage

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace LeanExe.X86.HorizonBetter
open LeanExe.X86.Link LeanExe.X86.Native
open Horizon.Better

abbrev source := Horizon.Better.compiled.module

def obj : Disk :=
  ⟨file_nat% "build/x86/better.o", file_size% "build/x86/better.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/better", file_size% "build/x86/better"⟩

theorem kept : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

run_cmd checkDecoder (Lean.mkIdent `image) (Lean.mkIdent `obj) obj.text (obj.entries.getD #[])

run_cmd
  Packed.checkCompilation (Lean.mkIdent `image) (Lean.mkIdent `obj)
    (Lean.mkIdent `source) source

theorem exact_object : Object.compileObject
    (binary_file% "../build/better.wasm") = .ok obj.contents :=
  ((artifacts artifact.roundTrip kept (by decide +kernel)).compile_iff (by decide +kernel)).mpr
    ⟨image_entries,image_entries_eq,image⟩

#print axioms exact_object
open Lean in
run_cmd do
  for ax in ← collectAxioms ``exact_object do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "exact_object depends on {ax}"

end LeanExe.X86.HorizonBetter
