module
public import Std
@[expose] public section
namespace Horizon

-- Latitude measured south of 90°, longitude east of -180°, in microdegrees.
-- For spacing 3 * 2^k arcseconds, supply s = 2500 * 2^k.
def gridCell (d s : UInt64) : UInt64 × UInt64 :=
  (3*d/s, 3*d%s)

def GridModel (d s : Nat) (y : UInt64 × UInt64) : Prop :=
  y.1.toNat * s + y.2.toNat = 3*d ∧ y.2.toNat < s

theorem grid_spec (d s : UInt64) (hd : d.toNat ≤ 360000000) (hs : 0 < s.toNat) :
    GridModel d.toNat s.toNat (gridCell d s) := by
  have h : ((3 : UInt64)*d).toNat = 3*d.toNat := by
    simp [UInt64.toNat_mul]; omega
  simp only [GridModel,gridCell,UInt64.toNat_div,UInt64.toNat_mod,h]
  exact ⟨Nat.div_add_mod' _ _, Nat.mod_lt _ hs⟩

-- No rounding between the column and row stages.
def gridMix (a b t s : UInt64) : UInt64 :=
  a*(s-t)+b*t

def mixNat (a b t s : Nat) := a*(s-t)+b*t

theorem grid_mix_spec (a b t s : UInt64) (k : Nat) (ha : a.toNat ≤ k)
    (hb : b.toNat ≤ k) (ht : t.toNat ≤ s.toNat) (hk : k*s.toNat < 2^64) :
    (gridMix a b t s).toNat = mixNat a.toNat b.toNat t.toNat s.toNat ∧
    (gridMix a b t s).toNat ≤ k*s.toNat := by
  have le := Nat.add_le_add (Nat.mul_le_mul_right (s.toNat-t.toNat) ha)
    (Nat.mul_le_mul_right t.toNat hb)
  rw [← Nat.mul_add, Nat.sub_add_cancel ht] at le
  simp only [gridMix,mixNat,UInt64.toNat_add,UInt64.toNat_mul,
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ht)]
  constructor <;> omega

def gridBlend (a b c d r t s : UInt64) : UInt64 :=
  gridMix (gridMix a b t s) (gridMix c d t s) r s

def weighted (a b c d r t s : Nat) :=
  (a*(s-t)+b*t)*(s-r)+(c*(s-t)+d*t)*r

theorem blend_spec (a b c d r t s : UInt64)
    (ha : a.toNat ≤ 65535) (hb : b.toNat ≤ 65535)
    (hc : c.toNat ≤ 65535) (hd : d.toNat ≤ 65535)
    (hr : r.toNat ≤ s.toNat) (ht : t.toNat ≤ s.toNat) (hs : s.toNat ≤ 320000) :
    (gridBlend a b c d r t s).toNat =
      weighted a.toNat b.toNat c.toNat d.toNat r.toNat t.toNat s.toNat := by
  have h : 65535*s.toNat < 2^64 := by omega
  have h' := Nat.mul_le_mul (Nat.mul_le_mul_left 65535 hs) hs
  have top := grid_mix_spec a b t s 65535 ha hb ht h
  have bot := grid_mix_spec c d t s 65535 hc hd ht h
  have result := grid_mix_spec _ _ r s _ top.2 bot.2 hr (by omega)
  rw [gridBlend,result.1,top.1,bot.1]
  rfl

-- int16 encoded as unsigned by adding 32768. The low bit is the wet flag.
def evenHeight (v : UInt64) : UInt64 := v - v%2

def sampleCell (a b c d r t s : UInt64) : UInt64 × UInt64 :=
  (gridBlend (evenHeight a) (evenHeight b) (evenHeight c) (evenHeight d) r t s,
   gridBlend (a%2) (b%2) (c%2) (d%2) r t s)

def SampleModel (a b c d r t s : Nat) (p : UInt64 × UInt64) : Prop :=
  p.1.toNat = weighted (a/2*2) (b/2*2) (c/2*2) (d/2*2) r t s ∧
  p.2.toNat = weighted (a%2) (b%2) (c%2) (d%2) r t s

theorem even_spec (v : UInt64) : (evenHeight v).toNat = v.toNat/2*2 := by
  have l : v%2 ≤ v := by simp [UInt64.le_iff_toNat_le,UInt64.toNat_mod]; omega
  simp [evenHeight,UInt64.toNat_sub_of_le _ _ l,UInt64.toNat_mod]; omega

theorem sample_spec (a b c d r t s : UInt64)
    (ha : a.toNat ≤ 65535) (hb : b.toNat ≤ 65535)
    (hc : c.toNat ≤ 65535) (hd : d.toNat ≤ 65535)
    (hr : r.toNat ≤ s.toNat) (ht : t.toNat ≤ s.toNat) (hs : s.toNat ≤ 320000) :
    SampleModel a.toNat b.toNat c.toNat d.toNat r.toNat t.toNat s.toNat (sampleCell a b c d r t s) := by
  simp only [SampleModel,sampleCell]
  constructor
  · rw [blend_spec _ _ _ _ r t s _ _ _ _ hr ht hs]
    all_goals simp only [even_spec] <;> omega
  · rw [blend_spec _ _ _ _ r t s _ _ _ _ hr ht hs]
    all_goals simp [UInt64.toNat_mod] <;> omega

def terrainMax (a b : UInt64) := if a < b then b else a

def peakCell (a b c d : UInt64) : UInt64 × UInt64 :=
  (evenHeight (terrainMax (terrainMax a b) (terrainMax c d)),
   if a%2 == 1 && b%2 == 1 && c%2 == 1 && d%2 == 1 then 1 else 0)

def PeakModel (a b c d : Nat) (p : UInt64 × UInt64) : Prop :=
  p.1.toNat = max (max (a/2*2) (b/2*2)) (max (c/2*2) (d/2*2)) ∧
  p.2.toNat = if a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1 ∧ d%2 = 1 then 1 else 0

theorem peak_spec (a b c d : UInt64) :
    PeakModel a.toNat b.toNat c.toNat d.toNat (peakCell a b c d) := by
  have highest (x y : UInt64) : (terrainMax x y).toNat/2*2 =
      max (x.toNat/2*2) (y.toNat/2*2) := by
    unfold terrainMax
    split <;> rename_i h <;> simp only [UInt64.lt_iff_toNat_lt] at h <;> omega
  simp only [PeakModel,peakCell,even_spec,highest, true_and,Bool.and_eq_true,beq_iff_eq,
    ← UInt64.toNat_inj,UInt64.toNat_mod]
  split <;> simp_all <;> grind

end Horizon
