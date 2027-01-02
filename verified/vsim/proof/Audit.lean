import vsim.proof.Linked
import vsim.proof.Negative
import vsim.proof.Trace
open VSIM
#print axioms VSIM.receipt_history
#print axioms VSIM.admitted_iff
open Lean in
run_cmd do
  for root in [``VSIM.Module.admission,``VSIM.Module.use,``admitted_iff,``receipt_history,``valid_age,``span_exact,
      ``Time.lt_iff,``Time.plus_exact,``rejected_vsim_init,``rejected_vsim_step] do
    for ax in ← collectAxioms root do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"

def VSIM.Linked.program : VSIM.Module :=
  ⟨_,_,_,_,Linked.vsim_init_file,Linked.vsim_step_file⟩
#print axioms VSIM.Linked.program
