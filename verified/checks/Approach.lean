module
public import Horizon.ApproachCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Approach

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  fixAction : Entry m "fixAction" 2 5 1
    (fun (a,b,c,d,e) => Horizon.fixAction a b c d e)
  courseDone : Entry m "courseDone" 3 9 1
    (fun (a,b,c,d,e,f,g,h,i) => Horizon.courseDone a b c d e f g h i)
  missedPoint : Entry m "missedPoint" 4 5 3
    (fun (a,b,c,d,e) => Horizon.missedPoint a b c d e)
  holdStep : Entry m "holdStep" 5 8 3
    (fun (a,b,c,d,e,f,g,h) => Horizon.holdStep a b c d e f g h)
  approachTarget : Entry m "approachTarget" 6 7 1
    (fun (a,b,c,d,e,f,g) => Horizon.approachTarget a b c d e f g)
  resolveLeg : Entry m "resolveLeg" 7 7 3
    (fun (a,b,c,d,e,f,g) => Horizon.resolveLeg a b c d e f g)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.fixAction.pure⟩,
    ⟨?_, ?_, compiled.courseDone.pure⟩,
    ⟨?_, ?_, compiled.missedPoint.pure⟩,
    ⟨?_, ?_, compiled.holdStep.pure⟩,
    ⟨?_, ?_, compiled.approachTarget.pure⟩,
    ⟨?_, ?_, compiled.resolveLeg.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

open Wasm

abbrev Output := UInt64 × UInt64 × UInt64

def Resolve (m : Wasm.Module) (env : HostEnv Unit) (s : Store Unit) :
    List LegFrame → Output → Prop
  | [], out => out = (0,0,0)
  | x::xs, out => ∃ tail : Output, Resolve m env s xs tail ∧
      Call m env s "resolveLeg" (x.done,x.id,x.track,x.goal,tail.1,tail.2.1,tail.2.2) out

theorem API.chain {m : Wasm.Module} (h : API m) (env : HostEnv Unit) (s : Store Unit)
    (xs : List LegFrame) : Resolve m env s xs (xs.foldr pickLeg (0,0,0)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let y := xs.foldr pickLeg (0,0,0)
    exact ⟨y, ih, h.resolveLeg.call env s (x.done,x.id,x.track,x.goal,y.1,y.2.1,y.2.2)⟩

structure Behavior (m : Wasm.Module) : Prop where
  coherent : ∀ env s x xs, Resolve m env s (x::xs) (expectedLeg x xs).words
  missed : ∀ env s (o p l a t : UInt64), l.toNat ≤ 200000 → t.toNat ≤ 200000 →
    ∃ y, Call m env s "missedPoint" (o,p,l,a,t) y ∧ Missed o p l a t y
  course : ∀ env s (k a t d n g r x l : UInt64), a.toNat ≤ 200000 →
    ∃ y : UInt64, Call m env s "courseDone" (k,a,t,d,n,g,r,x,l) y ∧
      (y = 1 ↔ CourseEnd k a t d n g r x l)
  fix : ∀ env s (x d l o m' : UInt64), ∃ y : UInt64, Call m env s "fixAction" (x,d,l,o,m') y ∧
    (y = 1 ↔ m' ≠ 1 ∧ d.toNat < 2500 ∧ (x.toNat ≤ l.toNat ∧ o ≠ 1 ∨ x = 0)) ∧
    (y = 2 ↔ x.toNat < 500 ∧ 2500 < d.toNat ∧ (m' ≠ 1 ∨ x ≠ 0))
  hold : ∀ env st (s l start turn x r a t : UInt64), a.toNat ≤ 200000 →
    ∃ y : Output, Call m env st "holdStep" (s,l,start,turn,x,r,a,t) y ∧
    let out := s = 1 ∨ (s = 0 ∧ start = 1)
    let fix := ¬out ∧ x = 1
    y.1 = (if out then (if turn = 1 then 2 else 1) else if fix then 1 else s) ∧
    (y.2.1 = 1 ↔ l = 1 ∨ (fix ∧ s = 2)) ∧
    (y.2.2 = 1 ↔ fix ∧ ((r = 1 ∧ (l = 1 ∨ s = 2)) ∨
      (r = 2 ∧ a ≠ 0 ∧ t ≠ 0 ∧ t.toNat ≤ a.toNat+100)))
  target : ∀ env s (miss f a b r i p : UInt64), ∃ y : UInt64,
    Call m env s "approachTarget" (miss,f,a,b,r,i,p) y ∧
    (miss = 1 → y = if r = 0 then p else r) ∧
    (miss ≠ 1 → f = 1 → y.toNat = max a.toNat b.toNat) ∧
    (miss ≠ 1 → f ≠ 1 → y = (if a ≠ 0 then a else if i ≠ 0 then i else p))
  uncoded : ∀ env s, Call m env s "missedPoint"
    ((0,1,0,66186,66036) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    ((1,0,66186) : Output)

theorem API.behavior {m : Wasm.Module} (api : API m) : Behavior m where
  coherent env s x xs := by
    rw [← resolve_spec]
    exact api.chain env s (x::xs)
  missed e s o p l a t hl ht :=
    ⟨_, api.missedPoint.call e s (o,p,l,a,t), missed_spec o p l a t hl ht⟩
  course e s k a t d n g r x l ha :=
    ⟨_, api.courseDone.call e s (k,a,t,d,n,g,r,x,l), course_done_spec k a t d n g r x l ha⟩
  fix e s x d l o k := ⟨_, api.fixAction.call e s (x,d,l,o,k), fix_action_spec x d l o k⟩
  hold e st s l start turn x r a t ha :=
    ⟨_, api.holdStep.call e st (s,l,start,turn,x,r,a,t), hold_spec s l start turn x r a t ha⟩
  target e s k f a b r i p :=
    ⟨_, api.approachTarget.call e s (k,f,a,b,r,i,p), target_spec k f a b r i p⟩
  uncoded e s := api.missedPoint.call e s (0,1,0,66186,66036)

file_theorems approach compiled "../build/approach.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/approach.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ approach_file approach_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Approach
