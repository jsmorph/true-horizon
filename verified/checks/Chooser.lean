module
public import Horizon.ChooserCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Airport

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem interface : ChooserABI compiled.module := by
  refine ⟨compiled.validity, ?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.offer.pure⟩, ⟨?_, ?_, compiled.settle.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

file_theorems chooser compiled "../build/chooser.wasm" from compiled.bytes

theorem artifact : Certified (fun d => ChooserABI d ∧ Selection d)
    compiled.module (binary_file% "../build/chooser.wasm") :=
  certify_chooser interface chooser_file chooser_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for n in [``artifact, ``sweep_correct, ``ranking_spec, ``settle_immediate, ``settle_wait] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Horizon.Airport
