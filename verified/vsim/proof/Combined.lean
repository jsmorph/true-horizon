import vsim.proof.Audit
import vsim.proof.Calls

def VSIM.Horizon.program : VSIM.Module :=
  ⟨_,_,_,_,VSIM.Horizon.vsim_init_file,VSIM.Horizon.vsim_step_file⟩
#print axioms VSIM.Horizon.program
