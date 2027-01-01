"""Compile and check the ELF code and descriptor of each linked command."""
from pathlib import Path
from subprocess import run
import os

from catalog import modules

mods = modules(True)
dest = Path("build/x86")
dest.mkdir(exist_ok=True)
dir = Path(".lake/packages/leanexe/x86")


def lean(*args):
    run(["lean", "-j1", "-s", "262144", *args], check=True)


def layout(m):
    stem = dest / m.name
    return f"""
namespace LeanExe.X86.Check{m.check}
open LeanExe.X86.Link
def obj : Disk := ⟨file_nat% "{stem}.o", file_size% "{stem}.o"⟩
def exe : Disk := ⟨file_nat% "{stem}", file_size% "{stem}"⟩

theorem kept : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel),preserved (by decide +kernel)⟩

theorem installed : Artifacts (binary_file% "../{m.name}.wasm")
    {m.namespace}.compiled.module obj exe :=
  artifacts {m.namespace}.artifact.roundTrip kept (by decide +kernel)
#print axioms installed
open Lean in
run_cmd do
  for ax in ← collectAxioms ``installed do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "installed depends on {'{ax}'}"
end LeanExe.X86.Check{m.check}
"""


# Avoid importing the x86 compiler in a separate process for every module.
emit = dest / "Objects.lean"
emit.write_text("""import DirectX86.Object
def main (names : List String) : IO Unit := do
  for name in names do
    let src ← IO.FS.readBinFile s!"build/{name}.wasm"
    let obj ← IO.ofExcept (LeanExe.X86.Native.Object.compileObject src)
    IO.FS.writeBinFile s!"build/x86/{name}.o" obj
""")
for m in mods:
    if Path(f"build/{m.name}.wasm").read_bytes() != m.data:
        raise SystemExit(f"Different {m.name} file")
lean("--run", str(emit), *(m.name for m in mods))
for m in mods:
    run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
         dir / "native.c", dir / "invoke.c", dest / f"{m.name}.o", "-o", dest / m.name],
        check=True)
proof = dest / "Installed.lean"
proof.write_text("".join(f"import checks.{m.check}\n" for m in mods) +
                 """import DirectX86.ObjectFile
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 80000000
""" + "".join(layout(m) for m in mods))
lean(str(proof))
print(f"Checked ELF layout and link preservation for {len(mods)} commands")
