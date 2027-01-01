module
public import Horizon.ChooserCompiled
public import Horizon.Certificate
public import Horizon.Shadow
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Airport

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem interface : ChooserABI compiled.module := by
  refine ⟨compiled.validity, ?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.offer.pure⟩, ⟨?_, ?_, compiled.settle.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

file_theorems chooser compiled "../build/chooser.wasm" from compiled.bytes

theorem artifact : Certified (fun d => ChooserABI d ∧ Selection d)
    compiled.module (binary_file% "../build/chooser.wasm") :=
  certify_chooser interface chooser_file chooser_file_decode

-- Transport the selected ID from calls on the decoded file back to the
-- original slots, including gaps and the alternate chooser's exclusion.
open Horizon.Shadow in
theorem panel_selection (m : Wasm.Module)
    (decoded : Wasm.Encoding.decode (binary_file% "../build/chooser.wasm") = .ok m)
    (env : Wasm.HostEnv Unit) (store : Wasm.Store Unit)
    (xs : Slots) (inc r s now : UInt64) (ex : Option (Fin 65535))
    (has : ∃ (i : Nat) (x : Candidate), xs[i]? = some (some x) ∧
      some x.airport ≠ ex ∧ 0 ≤ x.feet) :
    let old := incumbent xs inc (key ex)
    ∃ best, ∃ id rival since : UInt64,
      Offers m env store inc (key ex) emptyField (rows xs) best ∧
      Call m env store "settle" (best.id,best.raw,old.id,old.raw,r,s,now)
        (id,rival,since) ∧
      ∃ (i : Nat) (x : Candidate), xs[i]? = some (some x) ∧
        some x.airport ≠ ex ∧ 0 ≤ x.feet ∧ key (some x.airport) = id := by
  obtain ⟨i, x, hi, hx, hft⟩ := has
  have select := (artifact.decoded m decoded).2
  obtain ⟨best, id, rival, since, scan, call, f, hf, ok, reaches, selected⟩ :=
    select env store (rows xs) inc (key ex) r s now _ (current xs inc (key ex))
      ⟨encode x, (member xs _).mpr ⟨i, x, hi, rfl⟩, (admitted x ex).mpr hx, (sign x).mpr hft⟩
  obtain ⟨j, y, hj, rfl⟩ := (member xs f).mp hf
  exact ⟨best, id, rival, since, scan, call, j, y, hj, (admitted y ex).mp ok,
    (sign y).mp reaches, selected⟩

-- The native endpoint here is the translated Clight program. Printing C
-- and building a host binary remain outside this theorem.
open LeanExe.Native in
theorem chooserNative (A : LClight.Archi) (X : LClight.ExtSem) :
    Certified (fun d => ChooserABI d ∧ Selection d)
      compiled.module (binary_file% "../build/chooser.wasm") ∧
    (∀ m, Wasm.Encoding.decode (binary_file% "../build/chooser.wasm") = .ok m →
      translate 1 m = some compiled.translation) ∧
    NativeImpl compiled.offer.implements A X 1 compiled.translation ∧
    NativeImpl compiled.settle.implements A X 1 compiled.translation := by
  refine ⟨artifact, ?_, compiled.offer.native A X, compiled.settle.native A X⟩
  intro m hm
  have eq : m = compiled.module := Except.ok.inj (hm.symm.trans artifact.roundTrip)
  rw [eq]
  exact compiled.translation_eq

#print axioms artifact
#print axioms panel_selection
#print axioms chooserNative
#print axioms Shadow.extend_clock

open Lean in
run_cmd do
  for n in [``artifact, ``chooserNative, ``panel_selection, ``Shadow.extend_clock,
      ``sweep_correct, ``ranking_spec, ``settle_immediate, ``settle_wait] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Horizon.Airport
