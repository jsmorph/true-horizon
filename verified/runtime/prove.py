"""Run under the checked Lake environment. No fast imports or cached proof flags."""
from pathlib import Path
from subprocess import run
from concurrent.futures import ThreadPoolExecutor
import os

from catalog import modules, native

build = Path("build")
dest = build / "core"
mods = modules(True)


def lean(*args):
    run(["lean", "-j1", "-s", "65536", *args], check=True)


def check(m):
    name = m.check
    if (build / f"{m.name}.wasm").read_bytes() != m.data:
        raise SystemExit(f"Rebuilt {m.name} differs from the pinned artifact")
    lean("-o", f"build/checks/{name}.olean", f"checks/{name}.lean")


def goals(m):
    # Each conjunct explicitly uses this module's export implementation.
    c = m.namespace + ".compiled"
    terms = [f"NativeImpl {c}.{f}.implements A X 1 {c}.translation" for f, *_ in m.exports]
    proofs = [f"{c}.{f}.native A X" for f, *_ in m.exports]
    body = " ∧\n    ".join(terms)
    values = ",\n    ".join(proofs)
    return f"""
theorem native_{m.name} (A : LClight.Archi) (X : LClight.ExtSem) :
    (∀ d, Wasm.Encoding.decode (binary_file% "../{m.name}.wasm") = .ok d →
      d = {c}.module ∧ translate 1 d = some {c}.translation) ∧
    {body} := by
  refine ⟨?_, {values}⟩
  intro d hd
  have eq := Except.ok.inj (hd.symm.trans {m.namespace}.artifact.roundTrip)
  exact ⟨eq, by rw [eq]; exact {c}.translation_eq⟩

#print axioms native_{m.name}
"""


def native_file():
    text = "".join(f"import checks.{m.check}\n" for m in mods)
    text += """
open LeanExe.Native
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
"""
    text += "".join(goals(m) for m in mods)
    names = ", ".join(f"``native_{m.name}" for m in mods)
    return text + f"""
open Lean in
run_cmd do
  for n in [{names}] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{'{n}'} depends on {'{ax}'}"
"""


def main():
    dest.mkdir(exist_ok=True, parents=True)
    (build / "checks").mkdir(exist_ok=True)
    # Encode the actual constants used by the compiler proofs in one Lean process.
    emit = dest / "Encode.lean"
    with emit.open("w") as f:
        for m in mods:
            module = "Compiled" if m.name == "horizon" else m.check + "Compiled"
            print(f"import Horizon.{module}", file=f)
        print("import LeanExe.Encoding\n\ndef main : IO Unit := do", file=f)
        for m in mods:
            print(f'  IO.FS.writeBinFile "build/{m.name}.wasm" '
                  f'(← IO.ofExcept (Wasm.Encoding.encode {m.namespace}.compiled.module))', file=f)
    lean("--run", str(emit))
    with ThreadPoolExecutor(int(os.environ.get("PROOF_JOBS", "2"))) as pool:
        list(pool.map(check, mods))
    os.environ["LEAN_PATH"] += os.pathsep + str(build.resolve())
    for name in ("FinalPath", "Sequence"):
        lean(f"checks/{name}.lean")
    proof = dest / "Native.lean"
    proof.write_text(native_file())
    lean(str(proof))
    print(f"Checked {len(mods)} files and {sum(len(m.exports) for m in mods)} native exports", flush=True)
    pairs = [p for m in mods for p in (f"build/{m.name}.wasm", str(dest / f"{m.name}.inc"))]
    lean("--run", "runtime/Emit.lean", *pairs)
    native(mods, dest)


if __name__ == "__main__":
    main()
