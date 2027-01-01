import rv32.glide.Numerics
import rv32.glide.Tiles
import rv32.glide.Decision
import rv32.glide.Pipeline
open P4 GlideRV
def main : IO Unit := do
  IO.println ".option push\n.option norvc\n.option norelax"
  let entries := (programs ++ extra ++ tiles ++ decisions ++ numerics).map fun (n,ops) => (n,ops.map Op.instr ++ [ret])
  for (name, code) in entries ++ (Stream.loops ++ [("bestScan",bestScan)]).map (fun (n,l) => (n,Stream.instructions l)) do
    let sym := "glide_" ++ name
    IO.println s!".section .text.{sym},\"ax\",@progbits\n.balign 4\n.global {sym}\n.type {sym}, @function\n{sym}:"
    for instr in code do
      IO.println s!"  .4byte {encodeNat instr}"
    IO.println s!".size {sym}, .-{sym}"
  IO.println ".option pop"
