module
public import Horizon.TilesCompiled
public import Horizon.Certificate
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Tiles

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure API (m : Wasm.Module) : Prop where
  closed : m.imports = []
  noStart : m.startFunc = none
  retryChunk : Entry m "retryChunk" 3 4 1
    (fun (a,b,c,d) => Horizon.retryChunk a b c d)
  tileAddress : Entry m "tileAddress" 4 3 3
    (fun (a,b,c) => Horizon.tileAddress a b c)
  parentCell : Entry m "parentCell" 5 3 2
    (fun (a,b,c) => Horizon.parentCell a b c)
  tileSample : Entry m "tileSample" 6 4 2
    (fun (a,b,c,d) => Horizon.tileSample a b c d)

theorem api : API compiled.module := by
  refine ⟨?_, compiled.validity.shape.start,
    ⟨?_, ?_, compiled.retryChunk.pure⟩,
    ⟨?_, ?_, compiled.tileAddress.pure⟩,
    ⟨?_, ?_, compiled.parentCell.pure⟩,
    ⟨?_, ?_, compiled.tileSample.pure⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

open Wasm

def Reads (m : Wasm.Module) (e : HostEnv Unit) (s : Store Unit) :
    List (UInt64 × UInt64) → UInt64 × UInt64 → Prop
  | [], p => p = (32769,0)
  | x::xs, p => ∃ z : UInt64 × UInt64, Reads m e s xs z ∧
      Call m e s "tileSample" (x.1,x.2,z.1,z.2) p

theorem API.reads {m : Wasm.Module} (h : API m) (e : HostEnv Unit) (s : Store Unit)
    (xs : List (UInt64 × UInt64)) : Reads m e s xs (xs.foldr tileFold (32769,0)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let z := xs.foldr tileFold (32769,0)
    exact ⟨z,ih,h.tileSample.call e s (x.1,x.2,z.1,z.2)⟩

structure Behavior (m : Wasm.Module) : Prop where
  reads : ∀ e s xs, Reads m e s xs (firstSample xs)
  address : ∀ e s (i j w : UInt64), 0 < w.toNat →
    ∃ a, Call m e s "tileAddress" (i,j,w) a ∧ TileAddressModel i.toNat j.toNat w.toNat a
  parent : ∀ e s (i j w : UInt64), 0 < w.toNat → w.toNat%2 = 0 →
    ∃ a : UInt64 × UInt64, Call m e s "parentCell" (i,j,w) a ∧
      a.1.toNat*2 ≤ i.toNat ∧ i.toNat < a.1.toNat*2+2 ∧
      a.2.toNat*2 ≤ j.toNat%w.toNat ∧ j.toNat%w.toNat < a.2.toNat*2+2 ∧
      a.2.toNat < w.toNat/2
  retry : ∀ e s (st f b n : UInt64) (start dt : Nat),
    b.toNat = start%4294967296 → n.toNat = (start+dt)%4294967296 → dt < 4294967296 →
    ∃ y : UInt64, Call m e s "retryChunk" (st,f,b,n) y ∧
      (y = 1 ↔ st = 0 ∧ (f ≠ 1 ∨ 2000 ≤ dt))

theorem API.behavior {m : Wasm.Module} (h : API m) : Behavior m where
  reads e s xs := by rw [← tiles_spec]; exact h.reads e s xs
  address e s i j w hw :=
    ⟨_,h.tileAddress.call e s (i,j,w),tile_address_spec i j w hw⟩
  parent e s i j w hw even :=
    ⟨_,h.parentCell.call e s (i,j,w),parent_cell_spec i j w hw even⟩
  retry e s st f b n start dt hb hn hd :=
    ⟨_,h.retryChunk.call e s (st,f,b,n),retry_spec st f b n start dt hb hn hd⟩

file_theorems tiles compiled "../build/tiles.wasm" from compiled.bytes

theorem artifact : Certified (fun m => API m ∧ Behavior m)
    compiled.module (binary_file% "../build/tiles.wasm") :=
  certify compiled.validity ⟨api, api.behavior⟩ tiles_file tiles_file_decode

#print axioms artifact

open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Tiles
