import vsim.selection.SelectionInitRows
import vsim.selection.SelectionStepRows
open P4 VSIM
def main : IO Unit := do
  IO.println ".option push\n.option norvc\n.option norelax"
  for (sym,rows) in [("vsim_selection_init",SelectionInit.rows), ("vsim_selection_step",SelectionStep.rows)] do
    IO.println s!".section .text.{sym},\"ax\",@progbits\n.balign 4\n.global {sym}\n.type {sym}, @function\n{sym}:"
    for instr in codeOf rows do
      IO.println s!"  .4byte {encodeNat instr}"
    IO.println s!".size {sym}, .-{sym}"
  IO.println ".option pop"
