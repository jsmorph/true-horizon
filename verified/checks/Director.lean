module
public import Horizon.DirectorCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Director

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  navTurn : Entry m "navTurn" 3 3 1
    (fun (a,b,c) => Horizon.navTurn a b c)
  bankStep : Entry m "bankStep" 4 4 1
    (fun (a,b,c,d) => Horizon.bankStep a b c d)
  captureAlt : Entry m "captureAlt" 5 3 1
    (fun (a,b,c) => Horizon.captureAlt a b c)
  altitudeRate : Entry m "altitudeRate" 6 2 1
    (fun (a,b) => Horizon.altitudeRate a b)
  vsRate : Entry m "vsRate" 7 3 1
    (fun (a,b,c) => Horizon.vsRate a b c)
  pathRate : Entry m "pathRate" 8 2 1
    (fun (a,b) => Horizon.pathRate a b)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.navTurn.pure⟩,
    ⟨?_, ?_, compiled.bankStep.pure⟩,
    ⟨?_, ?_, compiled.captureAlt.pure⟩,
    ⟨?_, ?_, compiled.altitudeRate.pure⟩,
    ⟨?_, ?_, compiled.vsRate.pure⟩,
    ⟨?_, ?_, compiled.pathRate.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

structure Behavior (m : Wasm.Module) : Prop where
  nav : ∀ e s (d t x o cap ticks : UInt64), d.toNat < 3600 → t.toNat < 3600 → x.toNat ≤ 2000 →
    1800 ≤ o.toNat → o.toNat ≤ 5400 → cap.toNat ≤ 250 →
    ∃ turn y : UInt64, Call m e s "navTurn" (d,t,x) turn ∧
      Call m e s "bankStep" (turn,o,cap,ticks) y ∧ Turn d.toNat t.toNat x.toNat turn.toNat ∧
      BankModel turn.toNat o.toNat cap.toNat ticks.toNat y.toNat
  capture : ∀ e s (f d r : UInt64), d.toNat ≤ 100000 →
    ∃ y : UInt64, Call m e s "captureAlt" (f,d,r) y ∧
      (y = 1 ↔ d.toNat*5 ≤ (if f = 1 then max 200 r.toNat else r.toNat))
  speed : ∀ e s (u r a : UInt64), r.toNat ≤ 2000 → a.toNat ≤ 10000 →
    ∃ y : UInt64, Call m e s "vsRate" (u,r,a) y ∧ VsModel u r.toNat a.toNat y.toNat
  glidepath : ∀ e s (n b : UInt64), 600 ≤ n.toNat → n.toNat ≤ 10000 → b.toNat ≤ 10000 →
    ∃ y : UInt64, Call m e s "pathRate" (n,b) y ∧ PathRateModel n.toNat b.toNat y.toNat

theorem API.behavior {m : Wasm.Module} (a : API m) : Behavior m where
  nav e s d t x o b dt hd ht hx ho hh hb :=
    ⟨_, _, a.navTurn.call e s (d,t,x), a.bankStep.call e s (Horizon.navTurn d t x,o,b,dt),
      nav_spec d t x hd ht hx, bank_spec _ o b dt ho hh hb⟩
  capture e s f d r hd :=
    ⟨_, a.captureAlt.call e s (f,d,r), capture_spec f d r hd⟩
  speed e s u r b hr hb :=
    ⟨_, a.vsRate.call e s (u,r,b), vs_spec u r b hr hb⟩
  glidepath e s n b hn hmax hb :=
    ⟨_, a.pathRate.call e s (n,b), path_rate_spec n b hn hmax hb⟩

file_theorems director compiled "../build/director.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/director.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ director_file director_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Director
