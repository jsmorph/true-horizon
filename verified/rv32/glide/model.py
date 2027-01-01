"""Generate a P4 specialization of the pinned LeanExe machine in the build tree."""
from pathlib import Path
from sys import argv

src = Path(argv[1], "LeanExe/RV32/Machine.lean").read_text()
# The shipped model restricts instruction operands to x0-x7. The standard
# calling convention also needs x10-x17. The caller may use C instructions,
# so JALR can return to a halfword address. Data accesses stay word-aligned.
if src.count("field 8 (w /") != 3 or src.count("if target % 4 = 0") != 1:
    raise ValueError("review pinned machine")
src = src.replace("LeanExe.RV32", "P4").replace("Fin 8", "Fin 32")
src = src.replace("field 8 (w /", "field 32 (w /")
src = src.replace("if target % 4 = 0", "if target % 2 = 0")
# PC-relative upper immediate used by the linker for long direct calls.
# Append to the decoder candidates so existing encodings keep their order.
for old, new in (
    ("  | fencei\n", "  | fencei\n  | auipc (rd : Fin 32) (imm : Fin 1048576)\n"),
    ("  | .fencei => 0x100F", "  | .fencei => 0x100F\n  | .auipc rd imm => imm.val * 4096 + rd.val * 128 + 0x17"),
    (".fencei]", ".fencei, .auipc rd (field 1048576 (w / 4096))]"),
    ("  | .fencei => some { s with pc := next }",
     "  | .fencei => some { s with pc := next }\n  | .auipc rd imm => op rd (s.pc + UInt32.ofNat (imm.val * 4096))")):
    if src.count(old) != 1:
        raise ValueError("review AUIPC specialization")
    src = src.replace(old, new)
# AMOSWAP.W.AQRL (funct5=00001, aq=rl=1). One indivisible transition
# in the interleaving model. No device region or misaligned exchange.
for old, new in (
    ("  | fencei\n", "  | fencei\n  | swap (rd rs1 rs2 : Fin 32)\n"),
    ("  | .fencei => 0x100F", "  | .fencei => 0x100F\n  | .swap rd rs1 rs2 => rType 7 2 0x2F rd rs1 rs2"),
    (".fencei, .auipc", ".swap rd rs1 rs2, .fencei, .auipc"),
    ("  | .fencei => some { s with pc := next }",
     """  | .fencei => some { s with pc := next }
  | .swap rd rs1 rs2 =>
    let a := s.x rs1
    if a % 4 = 0 ∧ P.device a = false ∧ P.mapped a 4 = true then
      some { s.setX rd (load32 s.mem a) with mem := store32 s.mem a (s.x rs2), pc := next }
    else none""")):
    if src.count(old) != 1:
        raise ValueError("review AMOSWAP specialization")
    src = src.replace(old, new)
Path("build/rv32/rv32/glide/Machine.lean").write_text(src)
