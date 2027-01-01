module
public import Horizon.BetterCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Better

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  betterDwell : Entry m "betterDwell" 2 6 3
    (fun (p,a,d,i,s,h) => Horizon.betterDwell p a d i s h)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start, ?_, ?_, compiled.betterDwell.pure⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

-- Specified over a list of IDs reported since the last declaration.
-- The panel represents membership with a bit per airport.
def Behavior (m : Wasm.Module) : Prop :=
  ∀ env store (xs : List UInt64) (p a d i h : UInt64),
    xs.Nodup → a.toNat < 5000 → d.toNat < 2^32 →
    let seen : UInt64 := if i ∈ xs then 1 else 0
    ∃ y : UInt64 × UInt64 × UInt64,
      Call m env store "betterDwell" (p,a,d,i,seen,h) y ∧ DwellRule p a d i seen h y ∧
      let next := if y.2.2 = 0 then xs else i :: xs
      next.Nodup ∧ ∀ j ∈ xs, j ∈ next

theorem behavior : Behavior compiled.module := by
  intro env store xs p a d i h unique ha hd seen
  exact ⟨_, api.betterDwell.call env store (p,a,d,i,seen,h),
    better_spec p a d i seen h ha hd, remember_once xs p a d i h unique⟩

file_theorems better compiled "../build/better.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/better.wasm") :=
  certify compiled.validity ⟨api, behavior⟩ better_file better_file_decode

#print axioms artifact
open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Better
