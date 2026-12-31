module
public import Horizon.DescentCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Descent

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  appendLeg : Entry m "appendLeg" 2 2 1
    (fun (a,b) => Horizon.appendLeg a b)
  pathProfile : Entry m "pathProfile" 3 5 3
    (fun (a,b,c,d,e) => Horizon.pathProfile a b c d e)
  atMinimum : Entry m "atMinimum" 4 3 1
    (fun (a,b,c) => Horizon.atMinimum a b c)
  legLength : Entry m "legLength" 5 1 1 Horizon.legLength

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.appendLeg.pure⟩,
    ⟨?_, ?_, compiled.pathProfile.pure⟩,
    ⟨?_, ?_, compiled.atMinimum.pure⟩,
    ⟨?_, ?_, compiled.legLength.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

open Wasm

def LegCalls (m : Wasm.Module) (e : HostEnv Unit) (s : Store Unit) : List UInt64 → UInt64 → Prop
  | [], y => y = 0
  | x::xs, y => ∃ z : UInt64, LegCalls m e s xs z ∧ Call m e s "appendLeg" (x,z) y

theorem API.accumulate {m : Wasm.Module} (h : API m) (e : HostEnv Unit) (s : Store Unit)
    (xs : List UInt64) : LegCalls m e s xs (xs.foldr Horizon.appendLeg 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact ⟨_,ih,h.appendLeg.call e s (x,xs.foldr Horizon.appendLeg 0)⟩

structure Behavior (m : Wasm.Module) : Prop where
  straight : ∀ e s (x : UInt64), ∃ d : UInt64, Call m e s "legLength" x d ∧
    d.toNat = (x.toNat-400000000000000)/1000000
  profile : ∀ e s (xs : List UInt64) (x a v c : UInt64),
    x.toNat ≤ 800000000000000 → a.toNat ≤ 2000000000 → v.toNat ≤ 1000000 → c.toNat ≤ 200000000 →
    ∃ l y, LegCalls m e s xs l ∧ Call m e s "pathProfile" (l,x,a,v,c) y ∧
      l.toNat = min 2000000001 (xs.map UInt64.toNat).sum ∧
      ProfileModel (xs.map UInt64.toNat).sum x.toNat a.toNat v.toNat c.toNat y
  minimum : ∀ e s (a t d : UInt64), t.toNat ≤ 200000 →
    ∃ y : UInt64, Call m e s "atMinimum" (a,t,d) y ∧
      (y = 1 ↔ a ≠ 0 ∧ t ≠ 0 ∧ a.toNat ≤ t.toNat+(if d = 1 then 0 else 20))

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  straight e s x := ⟨_,h.legLength.call e s x,leg_length_spec x⟩
  profile e s xs x a v c hx ha hv hc := by
    let l := xs.foldr Horizon.appendLeg 0
    refine ⟨l,_,h.accumulate e s xs,h.pathProfile.call e s (l,x,a,v,c),path_sum_spec xs,?_⟩
    have p := path_profile_spec l x a v c hx ha hv hc
    have total : l.toNat = min 2000000001 (xs.map UInt64.toNat).sum := path_sum_spec xs
    by_cases ok : (xs.map UInt64.toNat).sum ≤ 2000000000
    · rwa [← (show l.toNat = (xs.map UInt64.toNat).sum by omega)]
    · exact ⟨fun _ => p.1 (by omega),fun le => False.elim (ok le)⟩
  minimum e s a t d ht := ⟨_,h.atMinimum.call e s (a,t,d),at_minimum_spec a t d ht⟩

file_theorems descent compiled "../build/descent.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/descent.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ descent_file descent_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Descent
