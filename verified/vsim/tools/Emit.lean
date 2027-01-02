import vsim.proof.InitRows
import vsim.proof.GateRows
open P4 VSIM
def main : IO Unit := do
  IO.println ".option push\n.option norvc\n.option norelax"
  for (sym,rows) in [("vsim_init",Init.rows), ("vsim_step",Gate.rows)] do
    IO.println s!".section .text.{sym},\"ax\",@progbits\n.balign 4\n.global {sym}\n.type {sym}, @function\n{sym}:"
    for instr in codeOf rows do
      IO.println s!"  .4byte {encodeNat instr}"
    IO.println s!".size {sym}, .-{sym}"
  IO.println ".option pop"
