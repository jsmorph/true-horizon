import rv32.glide.GeoRound
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def encode (k : Nat) (negative : Bool) : Pair :=
  ⟨UInt32.ofNat k,UInt32.ofNat (k / 2^32 + if negative then 2^31 else 0)⟩

theorem encoded {k : Nat} (bound : k ≤ capacity) (negative : Bool) :
    (encode k negative).key = k := by
  unfold capacity at bound
  cases negative <;> simp only [encode,Pair.key,UInt32.toNat_ofNat',Bool.false_eq_true,
    ↓reduceIte] <;> omega

-- A witness for the caller contract, including ties and overflow.
-- NaN payload and sign of exact zero are unobserved by this caller.
def subtractModel (a b : Pair) :=
  if a.finite ∧ b.finite then encode (nearest (distance a b)) (decide (a.value < b.value))
  else (⟨0,0x7ff80000⟩ : Pair)

theorem model_rounded (a b : Pair) : Rounded a b (subtractModel a b) := by
  unfold Rounded subtractModel
  split
  · have h := optimal (distance a b)
    simp only [Pair.finite,encoded h.1,Nat.not_lt]
    exact h.2
  · decide +kernel

-- Exercise arbitrary caller-save damage and a negative result other than -1.
def model (trash : State → Nat → W) : ROM :=
  ⟨subtractModel,fun a b => if a.key < b.key then 0x80000000 else if a.key = b.key then 0 else 1,trash⟩

theorem model_correct (trash : State → Nat → W) : Arithmetic (model trash) := by
  refine ⟨model_rounded,?_⟩
  intro x _
  simp only [model]
  split
  · rename_i lt
    exact ⟨fun _ => lt,fun _ => UInt32.le_refl _⟩
  · rename_i no
    split <;> exact iff_of_false (by decide) no

end GlideRV.Bridge.Glue.Flow.Geo
