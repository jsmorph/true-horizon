import rv32.glide.Programs
open P4 GlideRV
def main : IO Unit := do
  IO.println ".option push\n.option norvc\n.option norelax"
  for (name, ops) in programs do
    let sym := "glide_" ++ name
    IO.println s!".section .text.{sym},\"ax\",@progbits\n.balign 4\n.global {sym}\n.type {sym}, @function\n{sym}:"
    for instr in ops.map Op.instr ++ [ret] do
      IO.println s!"  .4byte {encodeNat instr}"
    IO.println s!".size {sym}, .-{sym}"
  IO.println ".option pop"
