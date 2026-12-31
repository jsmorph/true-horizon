module
public import Horizon.RangeCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Range

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  landField : Entry m "landField" 2 2 1
    (fun (a,b) => Horizon.landField a b)
  countNear : Entry m "countNear" 3 6 1
    (fun (a,b,c,d,e,f) => Horizon.countNear a b c d e f)
  glidePoint : Entry m "glidePoint" 4 7 2
    (fun (a,b,c,d,e,f,g) => Horizon.glidePoint a b c d e f g)
  rayReach : Entry m "rayReach" 5 3 1
    (fun (a,b,c) => Horizon.rayReach a b c)
  smoothRay : Entry m "smoothRay" 6 3 1
    (fun (a,b,c) => Horizon.smoothRay a b c)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.landField.pure⟩,
    ⟨?_, ?_, compiled.countNear.pure⟩,
    ⟨?_, ?_, compiled.glidePoint.pure⟩,
    ⟨?_, ?_, compiled.rayReach.pure⟩,
    ⟨?_, ?_, compiled.smoothRay.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

open Wasm

def RankCalls (m : Wasm.Module) (e : HostEnv Unit) (s : Store Unit) (x : Site) :
    List Site → UInt64 → Prop
  | [], y => y = 0
  | z::zs, y => ∃ n : UInt64, RankCalls m e s x zs n ∧
      Call m e s "countNear" (n,x.dist,x.id,z.dist,z.id,z.usable) y

def ReachCalls (m : Wasm.Module) (e : HostEnv Unit) (s : Store Unit) :
    List (UInt64 × UInt64) → UInt64 → Prop
  | [], y => y = 0
  | (t,d)::xs, y => ∃ n : UInt64, ReachCalls m e s xs n ∧
      Call m e s "rayReach" (t,d,n) y

theorem API.ranks {m : Wasm.Module} (h : API m) (e : HostEnv Unit) (s : Store Unit)
    (x : Site) (ys : List Site) : RankCalls m e s x ys (ys.foldr (countSite x) 0) := by
  induction ys with
  | nil => rfl
  | cons z zs ih =>
    exact ⟨_, ih, h.countNear.call e s (zs.foldr (countSite x) 0,x.dist,x.id,z.dist,z.id,z.usable)⟩

theorem API.reaches {m : Wasm.Module} (h : API m) (e : HostEnv Unit) (s : Store Unit)
    (xs : List (UInt64 × UInt64)) : ReachCalls m e s xs (xs.foldr rayStep 0) := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨t,d⟩ := z
    exact ⟨_, ih, h.rayReach.call e s (t,d,zs.foldr rayStep 0)⟩

structure Behavior (m : Wasm.Module) : Prop where
  eligible : ∀ e s (f r : UInt64), ∃ y : UInt64, Call m e s "landField" (f,r) y ∧
    (y = 1 ↔ f.toNat%4 ≠ 3 ∧ (f.toNat/4)%4 ≠ 3 ∧ 15 ≤ r.toNat)
  rank : ∀ e s x ys, ∃ y, RankCalls m e s x ys y ∧
    y.toNat = min 12 (ys.filter (earlierSite x)).length
  point : ∀ e s (a v d g r f k : UInt64),
    a.toNat ≤ 20000000 → v.toNat ≤ 5000000 → d.toNat ≤ 80000 →
    g.toNat ≤ 20000000 → r.toNat ≤ 500000 →
    ∃ p, Call m e s "glidePoint" (a,v,d,g,r,f,k) p ∧
      GlidePointModel a.toNat v.toNat d.toNat g.toNat r.toNat f.toNat k.toNat p
  reach : ∀ e s xs, ∃ y, ReachCalls m e s xs y ∧
    y.toNat = ((safeHits xs).map UInt64.toNat).foldr max 0
  smooth : ∀ e s (a b c : UInt64), a.toNat ≤ 80000 → b.toNat ≤ 80000 → c.toNat ≤ 80000 →
    ∃ y : UInt64, Call m e s "smoothRay" (a,b,c) y ∧
      y.toNat = min b.toNat ((a.toNat+2*b.toNat+c.toNat)/4)

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  eligible e s f r := ⟨_, h.landField.call e s (f,r), land_spec f r⟩
  rank e s x ys := ⟨_, h.ranks e s x ys, near_spec x ys⟩
  point e s a v d g r f k ha hv hd hg hr :=
    ⟨_, h.glidePoint.call e s (a,v,d,g,r,f,k), glide_point_spec a v d g r f k ha hv hd hg hr⟩
  reach e s xs := ⟨_, h.reaches e s xs, reach_spec xs⟩
  smooth e s a b c ha hb hc := ⟨_, h.smoothRay.call e s (a,b,c), smooth_spec a b c ha hb hc⟩

file_theorems range compiled "../build/range.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/range.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ range_file range_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Range
