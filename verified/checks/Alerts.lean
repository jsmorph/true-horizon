module
public import Horizon.AlertsCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Alerts

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  qualify : Entry m "qualify" 2 8 1
    (fun (a,b,c,d,e,f,g,h) => Horizon.qualify a b c d e f g h)
  recovery : Entry m "recovery" 3 8 1
    (fun (a,b,c,d,e,f,g,h) => Horizon.recovery a b c d e f g h)
  prefer : Entry m "prefer" 4 2 1
    (fun (a,b) => Horizon.prefer a b)
  flightCaution : Entry m "flightCaution" 5 6 1
    (fun (a,b,c,d,e,f) => Horizon.flightCaution a b c d e f)
  displayCause : Entry m "displayCause" 6 4 1
    (fun (a,b,c,d) => Horizon.displayCause a b c d)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.qualify.pure⟩,
    ⟨?_, ?_, compiled.recovery.pure⟩,
    ⟨?_, ?_, compiled.prefer.pure⟩,
    ⟨?_, ?_, compiled.flightCaution.pure⟩,
    ⟨?_, ?_, compiled.displayCause.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

open Wasm

def Votes (m : Wasm.Module) (env : HostEnv Unit) (s : Store Unit) :
    List UInt64 → UInt64 → Prop
  | [], y => y = 0
  | x :: xs, y => ∃ z : UInt64, Votes m env s xs z ∧ Call m env s "prefer" (x,z) y

def Winner (xs : List UInt64) (y : UInt64) : Prop :=
  (y = 0 ↔ ∀ x ∈ xs, x = 0) ∧ (y ≠ 0 → y ∈ xs) ∧ (∀ x ∈ xs, x ≠ 0 → y ≤ x)

theorem API.votes {m : Wasm.Module} (h : API m) (e : HostEnv Unit) (s : Store Unit)
    (xs : List UInt64) : ∃ y, Votes m e s xs y ∧ Winner xs y := by
  induction xs with
  | nil => exact ⟨0, rfl, by simp [Winner]⟩
  | cons x xs ih =>
    obtain ⟨z, run, null, mem, least⟩ := ih
    obtain ⟨either, zero, left, right⟩ := prefer_spec x z
    refine ⟨Horizon.prefer x z, ⟨z, run, h.prefer.call e s (x,z)⟩, ?_, ?_, ?_⟩
    · simp [zero, null]
    · intro hy
      rcases either with a | b
      · exact List.mem_cons.mpr (.inl a)
      · rw [b] at hy ⊢
        exact List.mem_cons.mpr (.inr (mem hy))
    · intro k hk pos
      rcases List.mem_cons.mp hk with a | b
      · subst k; exact left pos
      · have nz : z ≠ 0 := fun eq => pos (null.mp eq k b)
        exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp (right nz))
          (UInt64.le_iff_toNat_le.mp (least k b pos)))

structure Behavior (m : Wasm.Module) : Prop where
  priority : ∀ e s xs, ∃ y, Votes m e s xs y ∧ Winner xs y
  holds : ∀ e s (a d ok x hi lo far wait : UInt64),
    a.toNat ≤ wait.toNat + 1 → wait.toNat ≤ 10000 → d.toNat < 4294967296 →
    ∃ y, Call m e s "qualify" (a,d,ok,x,hi,lo,far,wait) y ∧ Qualification a d ok x hi lo far wait y
  order : ∀ e s (age : UInt64),
    Call m e s "flightCaution" ((0,1,0,1,0,0) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
      (270 : UInt64) ∧
    Call m e s "flightCaution" ((1,1,0,1,0,0) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
      (175 : UInt64) ∧
    Call m e s "displayCause" ((270,285,1,age) : UInt64 × UInt64 × UInt64 × UInt64) (270 : UInt64) ∧
    Call m e s "displayCause" ((175,270,1,age) : UInt64 × UInt64 × UInt64 × UInt64) (175 : UInt64)

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  priority := h.votes
  holds e s a d ok x hi lo far wait ha hw hd :=
    ⟨_, h.qualify.call e s (a,d,ok,x,hi,lo,far,wait), qualify_spec a d ok x hi lo far wait ha hw hd⟩
  order e s age := by
    refine ⟨h.flightCaution.call e s (0,1,0,1,0,0), h.flightCaution.call e s (1,1,0,1,0,0), ?_, ?_⟩
    · simpa [Horizon.displayCause, Horizon.prefer] using h.displayCause.call e s (270,285,1,age)
    · simpa [Horizon.displayCause, Horizon.prefer] using h.displayCause.call e s (175,270,1,age)

file_theorems alerts compiled "../build/alerts.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/alerts.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ alerts_file alerts_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Alerts
