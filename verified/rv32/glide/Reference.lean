import rv32.glide.Traces
import Horizon.Paths
import Horizon.Range
import Horizon.Energy
import Horizon.Radial
open Horizon
namespace GlideRV
set_option maxHeartbeats 4000000

-- These theorems compare the actual P4 calls to the UInt64 Lean definitions
-- used by the Wasm modules. WAMR execution is tested separately.
def Called (pc : W) (bytes : List UInt8) (ops : body) (x : Regs) (y : Pair) :=
  Invoked pc bytes ops (· = x) y

private theorem post {pc bytes ops x y rule}
    (proof : Verified pc bytes ops rule) (h : Called pc bytes ops x y) : rule x y := by
  obtain ⟨r,rfl,ans⟩ := invocation proof h
  exact ans

theorem costs_reference {x y} (call : Called pc_costs app_costs costs x y)
    (hv : (x 10).toNat ≤ 300) (hw : (x 11).toNat ≤ (x 10).toNat)
    (ht : (x 12).toNat ≤ 180) (lo : 400 ≤ (x 13).toNat) (hi : (x 13).toNat ≤ 6000) :
    let ref := Horizon.costs (x 10).toUInt64 (x 11).toUInt64 (x 12).toUInt64 (x 13).toUInt64 0 0
    y.1.toNat = ref.1.toNat ∧ y.2.toNat = ref.2.1.toNat := by
  have native := post costs_file.2.2 call hv hw ht lo hi
  have ref := costs_spec (x 10).toUInt64 (x 11).toUInt64 (x 12).toUInt64 (x 13).toUInt64 0 0
    (by rw [UInt32.toNat_toUInt64]; omega) (by rw [UInt32.toNat_toUInt64]; omega)
    (by rwa [UInt32.toNat_toUInt64]) (by rwa [UInt32.toNat_toUInt64])
    (by rwa [UInt32.toNat_toUInt64]) (by decide)
  simp only [UInt32.toNat_toUInt64] at ref
  exact ⟨native.1.trans ref.1.symm,native.2.1.trans ref.2.1.symm⟩

theorem smooth_reference {x y} (call : Called pc_smooth app_smooth smooth x y)
    (ha : (x 10).toNat ≤ 80000) (hb : (x 11).toNat ≤ 80000) (hc : (x 12).toNat ≤ 80000) :
    y.1.toNat = (smoothRay (x 10).toUInt64 (x 11).toUInt64 (x 12).toUInt64).toNat := by
  rw [post smooth_file.2.2 call ha hb hc, smooth_spec] <;> simp [ha,hb,hc]

private theorem root_unique {v c f g : Nat}
    (a : f*f+c*c ≤ v*v) (b : v*v < (f+1)*(f+1)+c*c)
    (i : g*g+c*c ≤ v*v) (j : v*v < (g+1)*(g+1)+c*c) : f = g := by
  rcases Nat.lt_trichotomy f g with lt|eq|gt
  · have l := Nat.mul_le_mul (show f+1 ≤ g from lt) (show f+1 ≤ g from lt); omega
  · exact eq
  · have l := Nat.mul_le_mul (show g+1 ≤ f from gt) (show g+1 ≤ f from gt); omega

theorem wind_reference {x y} (call : Called pc_wind app_wind wind x y)
    (hv : (x 10).toNat ≤ 3000) (hc : (x 11).toNat ≤ 10000) (hf : (x 12).toNat ≤ 10000)
    (hh : (x 13).toNat ≤ 10000) (ht : (x 14).toNat ≤ 10000)
    (lo : 400 ≤ (x 15).toNat) (hi : (x 15).toNat ≤ 6000) :
    let root := windForward (x 10).toUInt64 (x 11).toUInt64
    let ref := windRate (x 10).toUInt64 (x 11).toUInt64 (x 12).toUInt64
      (x 13).toUInt64 (x 14).toUInt64 (x 15).toUInt64
    if (x 12).toNat = root.toNat ∧ ref.1 = 1 then
      y.1.toNat = ref.2.toNat ∧ y.2.toNat = (x 12).toNat+(x 14).toNat-(x 13).toNat
    else y = (0,0) := by
  have native := post wind_file.2.2 call hv hc hf hh ht lo hi
  have ref := wind_spec (x 10).toUInt64 (x 11).toUInt64 (x 12).toUInt64 (x 13).toUInt64
    (x 14).toUInt64 (x 15).toUInt64 (by rw [UInt32.toNat_toUInt64]; omega)
    (by rwa [UInt32.toNat_toUInt64]) (by rwa [UInt32.toNat_toUInt64]) (by rwa [UInt32.toNat_toUInt64])
  have root := forward_spec (x 10).toUInt64 (x 11).toUInt64 (by rw [UInt32.toNat_toUInt64]; omega)
  simp only [ForwardLimit,UInt32.toNat_toUInt64] at ref root
  dsimp only at native ⊢
  split
  · rename_i ok
    obtain ⟨c,f,g,_⟩ := ref.1.mp ok.2
    have upper := (root.2 c).2
    rw [← ok.1] at upper
    rw [ite_eq_left] at native
    · exact ⟨native.1.trans (ref.2 ok.2).2.symm,native.2⟩
    · exact ⟨c,f,upper,by omega,g⟩
  · rename_i bad
    split at native
    · rename_i ok
      have cert := root.2 ok.1
      exact False.elim (bad ⟨root_unique ok.2.1 ok.2.2.1 cert.1 cert.2,
        ref.1.mpr ⟨ok.1,ok.2.1,ok.2.2.2.2,lo,hi⟩⟩)
    · exact native

-- Convert whole ft/NM and feet to the Wasm input grid of hundredths.
private def cents (x : W) : UInt64 := 100*x.toUInt64
private theorem cents_value (x : W) : (cents x).toNat = 100*x.toNat := by
  have bound := x.toNat_lt
  simp only [cents,UInt64.toNat_mul,UInt64.reduceToNat,UInt32.toNat_toUInt64]
  omega

theorem point_reference {x y} (call : Called pc_point app_point point x y)
    (ha : (x 10).toNat ≤ 20000000) (hv : (x 11).toNat ≤ 50000) (hd : (x 12).toNat ≤ 80000)
    (hg : (x 13).toNat ≤ 20000000) (hr : (x 14).toNat ≤ 5000)
    (hl : (x 12).toNat * (x 11).toNat ≤ 750000000) (hf : (x 15).toNat ≤ 1) (hk : (x 16).toNat ≤ 1) :
    let ref := glidePoint (x 10).toUInt64 (cents (x 11)) (x 12).toUInt64 (x 13).toUInt64
      (cents (x 14)) (x 15).toUInt64 (x 16).toUInt64
    ref.1.toNat = 800000000000 + 100*y.1.toNat ∧ ref.2.toNat = y.2.toNat := by
  have native := post point_file.2.2 call ha hv hd hg hr hl hf hk
  have ref := glide_point_spec (x 10).toUInt64 (cents (x 11)) (x 12).toUInt64 (x 13).toUInt64
    (cents (x 14)) (x 15).toUInt64 (x 16).toUInt64
    (by rwa [UInt32.toNat_toUInt64]) (by rw [cents_value]; omega)
    (by rwa [UInt32.toNat_toUInt64]) (by rwa [UInt32.toNat_toUInt64]) (by rw [cents_value]; omega)
  have need : min (x 12).toNat 2000 * (100*(x 14).toNat) =
      100 * (min (x 12).toNat 2000 * (x 14).toNat) := Nat.mul_left_comm _ _ _
  have loss : 2 * (x 12).toNat * (100*(x 11).toNat) =
      100 * (2*((x 12).toNat*(x 11).toNat)) := by
    rw [Nat.mul_left_comm (2 * (x 12).toNat),Nat.mul_assoc 2]
  have due (f n : Nat) : (if f = 1 then 100*n else min (100*n) 60000000) =
      100 * (if f = 1 then n else min n 600000) := by split <;> omega
  simp only [GlidePointModel,UInt32.toNat_toUInt64,cents_value,need,loss,due] at ref
  obtain ⟨balance,tag⟩ := native
  obtain ⟨total,label⟩ := ref
  dsimp only
  constructor
  · omega
  · rw [label,tag]
    repeat' first | rfl | split | (simp only [UInt32.reduceToNat] <;> omega)

theorem start_reference {x y} (call : Called pc_start app_start start x y)
    (ha : (x 10).toNat ≤ 20000000) (hl : ((x 11).toNat+(x 12).toNat)*100 ≤ 20000000) :
    let ref := glideBudget (x 10).toUInt64 (cents (x 11)) (cents (x 12)) 0 0 0
    (ref.1 = 1 ↔ y.1.toNat ≤ 20000000) ∧ (ref.1 = 1 → y.1.toNat = ref.2.toNat) := by
  have native := post start_file.2.2 call ha hl
  have eq : (cents (x 11)+cents (x 12)).toNat = ((x 11).toNat+(x 12).toNat)*100 := by
    rw [UInt64.toNat_add,cents_value,cents_value]; omega
  simp [glideBudget,UInt64.le_iff_toNat_le,eq,UInt32.toNat_toUInt64]
  split at native <;> rename_i h <;> simp [h,UInt64.toNat_sub,eq] <;> omega

def widen (p : Pair) := (p.1.toUInt64,p.2.toUInt64)

private theorem sameHits (xs : List Pair) : safeReach xs =
    ((safeHits (xs.map widen)).map UInt64.toNat).foldr max 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨t,d⟩ := p
    by_cases a : t = 1
    · simpa [a,widen,safeReach,safeHits] using ih
    by_cases b : t = 2
    · simp [b,widen,safeReach,safeHits,UInt32.toNat_toUInt64] at ih ⊢
      rw [ih]
    have a' : t.toUInt64 ≠ 1 := by
      intro h; apply a
      rw [← UInt32.toNat_inj,← UInt32.toNat_toUInt64,h]; rfl
    have b' : t.toUInt64 ≠ 2 := by
      intro h; apply b
      rw [← UInt32.toNat_inj,← UInt32.toNat_toUInt64,h]; rfl
    simp [widen,safeReach,safeHits,a,b,a',b']

theorem ray_reference {xs out} (h : Ray xs 0 out) :
    out.toNat = ((xs.map widen).foldr rayStep 0).toNat := by
  rw [ray_image h,reach_spec, sameHits]; exact Nat.zero_max _

open Lean in
run_cmd do
  for thm in [``wind_reference,``costs_reference,``point_reference,``smooth_reference,
              ``start_reference,``ray_reference] do
    for ax in ← collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {thm}"
end GlideRV
