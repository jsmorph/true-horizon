module
public import Horizon.SamplingCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Sampling

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  gridCell : Entry m "gridCell" 2 2 2
    (fun (a,b) => Horizon.gridCell a b)
  sampleCell : Entry m "sampleCell" 6 7 2
    (fun (a,b,c,d,e,f,g) => Horizon.sampleCell a b c d e f g)
  peakCell : Entry m "peakCell" 8 4 2
    (fun (a,b,c,d) => Horizon.peakCell a b c d)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.gridCell.pure⟩,
    ⟨?_, ?_, compiled.sampleCell.pure⟩,
    ⟨?_, ?_, compiled.peakCell.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

structure Behavior (m : Wasm.Module) : Prop where
  grid : ∀ e st (d s : UInt64), d.toNat ≤ 360000000 → 0 < s.toNat →
    ∃ y, Call m e st "gridCell" (d,s) y ∧ GridModel d.toNat s.toNat y
  blend : ∀ e st (a b c d r t s : UInt64),
    a.toNat ≤ 65535 → b.toNat ≤ 65535 → c.toNat ≤ 65535 → d.toNat ≤ 65535 →
    r.toNat ≤ s.toNat → t.toNat ≤ s.toNat → s.toNat ≤ 320000 →
    ∃ p, Call m e st "sampleCell" (a,b,c,d,r,t,s) p ∧
      SampleModel a.toNat b.toNat c.toNat d.toNat r.toNat t.toNat s.toNat p
  peak : ∀ e st (a b c d : UInt64), ∃ p, Call m e st "peakCell" (a,b,c,d) p ∧
    PeakModel a.toNat b.toNat c.toNat d.toNat p

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  grid e st d s hd hs :=
    ⟨_, h.gridCell.call e st (d,s), grid_spec d s hd hs⟩
  blend e st a b c d r t s ha hb hc hd hr ht hs :=
    ⟨_, h.sampleCell.call e st (a,b,c,d,r,t,s), sample_spec a b c d r t s ha hb hc hd hr ht hs⟩
  peak e st a b c d :=
    ⟨_, h.peakCell.call e st (a,b,c,d), peak_spec a b c d⟩

file_theorems sampling compiled "../build/sampling.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/sampling.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ sampling_file sampling_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Sampling
