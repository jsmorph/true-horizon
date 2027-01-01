module
public import Horizon.VectorsCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Vectors

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  chooseJoin : Entry m "chooseJoin" 2 4 1
    (fun (a,b,c,d) => Horizon.chooseJoin a b c d)
  joinKind : Entry m "joinKind" 3 8 1
    (fun (a,b,c,d,e,f,g,h) => Horizon.joinKind a b c d e f g h)
  joinOffset : Entry m "joinOffset" 4 3 2
    (fun (a,b,c) => Horizon.joinOffset a b c)
  shiftFix : Entry m "shiftFix" 5 2 1
    (fun (a,b) => Horizon.shiftFix a b)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.chooseJoin.pure⟩,
    ⟨?_, ?_, compiled.joinKind.pure⟩,
    ⟨?_, ?_, compiled.joinOffset.pure⟩,
    ⟨?_, ?_, compiled.shiftFix.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

open Wasm

def Scan (m : Wasm.Module) (e : HostEnv Unit) (s : Store Unit) :
    UInt64 → List JoinPair → UInt64 → Prop
  | first, [], z => z = first
  | first, p::ps, z => ∃ y : UInt64, Call m e s "chooseJoin" (first,p.id,p.straight,p.ahead) y ∧
      Scan m e s y ps z

theorem API.search {m : Wasm.Module} (h : API m) (e : HostEnv Unit) (s : Store Unit)
    (f : UInt64) (ps : List JoinPair) :
    Scan m e s f ps (ps.foldl (fun z p => Horizon.chooseJoin z p.id p.straight p.ahead) f) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => exact ⟨_,h.chooseJoin.call e s (f,p.id,p.straight,p.ahead),ih _⟩

structure Behavior (m : Wasm.Module) : Prop where
  search : ∀ e s (f : UInt64) (ps : List JoinPair), Scan m e s f ps (bestJoin f ps)
  choose : ∀ e s (f n a d t b x : UInt64) (ps : List JoinPair),
    ∃ y, Call m e s "joinKind" (f,bestJoin f ps,n,a,d,t,b,x) y ∧
      JoinKindModel f (bestJoin f ps) n a d t b x y
  offset : ∀ e s (k u v : UInt64), u.toNat ≤ 2000000 → v.toNat ≤ 2000000 →
    ∃ z, Call m e s "joinOffset" (k,u,v) z ∧ JoinOffsetModel k u v z
  index : ∀ e s (p i : UInt64), i.toNat ≤ 63 →
    ∃ z : UInt64, Call m e s "shiftFix" (p,i) z ∧
      z.toNat = i.toNat + (if 0 < p.toNat ∧ p.toNat ≤ i.toNat then 1 else 0) ∧ z.toNat ≤ 64

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  search e s f ps := by rw [← join_choice]; exact h.search e s f ps
  choose e s f n a d t b x ps :=
    ⟨_,h.joinKind.call e s (f,bestJoin f ps,n,a,d,t,b,x),join_kind_spec f (bestJoin f ps) n a d t b x⟩
  offset e s k u v hu hv := ⟨_,h.joinOffset.call e s (k,u,v),join_offset_spec k u v hu hv⟩
  index e s p i hi := ⟨_,h.shiftFix.call e s (p,i),shift_spec p i hi⟩

file_theorems vectors compiled "../build/vectors.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/vectors.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ vectors_file vectors_file_decode

#print axioms artifact
open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Vectors
