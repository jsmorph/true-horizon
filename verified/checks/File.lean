module
public import Horizon.Checked
public import LeanExe.Pipeline.FileBytes
public import Horizon.Certificate

@[expose] public section
namespace Horizon
open Wasm

file_theorems core compiled "../build/horizon.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
theorem artifact : Certified (fun m => Interface m ∧ Behavior m)
    compiled.module (binary_file% "../build/horizon.wasm") :=
  certify compiled.validity ⟨interface, interface.behavior⟩ core_file core_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "The executable proof depends on {ax}"

end Horizon
