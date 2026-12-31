module
public import Horizon.Phase
@[expose] public section
namespace Horizon

-- Raw 32-bit times and a separate failure bit. Only empty slots can
-- be requested. Do not apply the timeout to an outstanding read.
def retryChunk (state failed stamp now : UInt64) : UInt64 :=
  if state = 0 && (failed ≠ 1 || tick32 stamp now ≥ 2000) then 1 else 0

theorem retry_spec (s f b n : UInt64) (start dt : Nat)
    (hb : b.toNat = start%4294967296) (hn : n.toNat = (start+dt)%4294967296)
    (hd : dt < 4294967296) :
    retryChunk s f b n = 1 ↔ s = 0 ∧ (f ≠ 1 ∨ 2000 ≤ dt) := by
  simp [retryChunk,ge_iff_le,UInt64.le_iff_toNat_le,tick_spec b n start dt hb hn hd]; grind

-- Nonnegative row. For a negative column, add a full row width
-- before entering the unsigned interface.
def tileAddress (row col width : UInt64) : UInt64 × UInt64 × UInt64 :=
  let j := col%width
  (row/256,j/256,(row%256)*256+j%256)

def TileAddressModel (i j w : Nat) (a : UInt64 × UInt64 × UInt64) : Prop :=
  a.2.2.toNat < 65536 ∧
  a.1.toNat*256+a.2.2.toNat/256 = i ∧
  a.2.1.toNat*256+a.2.2.toNat%256 = j%w ∧ j%w < w

theorem tile_address_spec (i j w : UInt64) (hw : 0 < w.toNat) :
    TileAddressModel i.toNat j.toNat w.toNat (tileAddress i j w) := by
  have small := Nat.mod_lt j.toNat hw
  simp only [tileAddress,TileAddressModel,UInt64.toNat_div,UInt64.toNat_mod,UInt64.toNat_add,
    UInt64.toNat_mul,UInt64.reduceToNat]
  omega

def parentCell (row col width : UInt64) : UInt64 × UInt64 :=
  (row/2,(col%width)/2)

theorem parent_cell_spec (i j w : UInt64) (hw : 0 < w.toNat) (even : w.toNat%2 = 0) :
    let a := parentCell i j w
    a.1.toNat*2 ≤ i.toNat ∧ i.toNat < a.1.toNat*2+2 ∧
    a.2.toNat*2 ≤ j.toNat%w.toNat ∧ j.toNat%w.toNat < a.2.toNat*2+2 ∧
    a.2.toNat < w.toNat/2 := by
  have small := Nat.mod_lt j.toNat hw
  simp only [parentCell,UInt64.toNat_div,UInt64.toNat_mod,UInt64.reduceToNat]
  omega

-- Present and explicitly absent (water) both resolve the level. An
-- unread level uses the coarser result without upgrading its quality.
-- Quality 2 = exact, 1 = fallback, 0 = unknown. Missing data and water
-- share the display fill value, but never the validity flag.
def tileSample (state word coarse quality : UInt64) : UInt64 × UInt64 :=
  if state = 2 then (word,2)
  else if state = 3 then (32769,2)
  else if quality = 0 then (32769,0) else (coarse,1)

def tileFold (x z : UInt64 × UInt64) := tileSample x.1 x.2 z.1 z.2

def readableTile (x : UInt64 × UInt64) := x.1 == 2 || x.1 == 3

def firstSample (xs : List (UInt64 × UInt64)) : UInt64 × UInt64 :=
  match xs.find? readableTile with
  | none => (32769,0)
  | some x =>
    (if x.1 = 3 then 32769 else x.2,if xs.head?.any readableTile then 2 else 1)

theorem tiles_spec (xs : List (UInt64 × UInt64)) :
    xs.foldr tileFold (32769,0) = firstSample xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons,ih]
    by_cases a : x.1 = 2
    · simp [tileFold,tileSample,firstSample,readableTile,a]
    by_cases b : x.1 = 3
    · simp [tileFold,tileSample,firstSample,readableTile,b]
    simp [tileFold,tileSample,firstSample,readableTile,a,b]
    grind

end Horizon
