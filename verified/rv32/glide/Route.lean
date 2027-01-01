import rv32.glide.Chain
open Horizon
namespace GlideRV
open GlideRV.Stream
set_option maxHeartbeats 2000000

-- These labels are the input to the existing UInt64 ray fold. Construct
-- them independently of the machine's active flag and previous winner.
def labels (c : Config) : List W → Nat → List (UInt64 × UInt64)
  | [], _ => []
  | w::ws, d =>
    let t := d+c.stride
    let tag := if passable c t w then
      if spaceAt c t w ≥ 2000000000+ask c t then 2 else 1
      else 0
    (tag,UInt64.ofNat t)::labels c ws t

theorem hits (c : Config) (xs : List W) (d : Nat) (bound : d+xs.length*c.stride ≤ 80000) :
    furthest c xs d = ((safeHits (labels c xs d)).map UInt64.toNat).foldr max 0 := by
  induction xs generalizing d with
  | nil => rfl
  | cons w xs ih =>
    rw [List.length_cons,Nat.add_mul,Nat.one_mul] at bound
    specialize ih (d+c.stride) (by omega)
    by_cases h : passable c (d+c.stride) w
    · by_cases h' : spaceAt c (d+c.stride) w ≥ 2000000000+ask c (d+c.stride)
      · simp [furthest,labels,safeHits,h,h',UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (show d+c.stride < 2^64 by omega)] at ih ⊢
        rw [ih]
      · simpa [furthest,labels,safeHits,h,h'] using ih
    · simp [furthest,labels,safeHits,h]

theorem ray_reference {r xs y} (call : ReadCall pc_rayScan app_rayScan (scan true) r xs y)
    (hl : Limits (params r) (xs.length*(r 13).toNat)) (hw : ∀ w ∈ xs, w.toNat ≤ 20000001) :
    y.1.toNat = ((labels (params r) xs 0).foldr rayStep 0).toNat := by
  rw [ray_image call hl hw,reach_spec,hits _ _ _ (by rw [Nat.zero_add]; exact hl.2.2.2.2.1)]

-- The host passes the planner's count to the scan. The proof discharges
-- the scan's last-distance and loss bounds for both types of route.
structure Planned (r : Regs) (xs : List W) (endDistance : W) where
  x : Regs
  y : Pair
  call : Called pc_plan app_plan plan x y
  stop : x 10 = endDistance
  step : x 11 = r 13
  rate : x 12 = r 11
  count : y.1.toNat = xs.length
  endLo : 0 < endDistance.toNat
  endHi : endDistance.toNat ≤ 80000
  alt : (r 10).toNat ≤ 20000000
  pos : 0 < (r 11).toNat
  loss : (r 11).toNat ≤ 50000
  reserve : (r 12).toNat ≤ 5000
  stride : 0 < (r 13).toNat

theorem planned_image {r xs e} (p : Planned r xs e) :
    Limits (params r) (xs.length*(r 13).toNat) ∧ xs.length < 80000 ∧
    ∀ i, i ≤ xs.length ↔ i*(r 13).toNat < e.toNat ∧
      i*(r 13).toNat*(r 11).toNat ≤ 750000000 := by
  have u := post plan_file.2.2 p.call
  simp only [PlanRule,p.step,p.stop,p.rate,p.count] at u
  specialize u p.endLo p.stride p.pos
  obtain ⟨a,b⟩ := (u xs.length).mp (Nat.le_refl _)
  have := p.endHi
  have lt := Nat.mul_le_mul_left xs.length (show 1 ≤ (r 13).toNat from p.stride)
  rw [Nat.mul_one] at lt
  exact ⟨⟨p.alt,p.loss,p.reserve,p.stride,by omega,b⟩,by omega,u⟩

-- In the monotone range of an accepted field route, no point can be
-- silently dropped by the planner's product limit.
theorem field_image {r xs y e} (p : Planned r xs e)
    (fit : e.toNat*(r 11).toNat ≤ 750000000)
    (call : ReadCall pc_fieldScan app_fieldScan (scan false) r xs y)
    (hw : ∀ w ∈ xs, w.toNat ≤ 20000001) :
    (∀ i, i ≤ xs.length ↔ i*(r 13).toNat < e.toNat) ∧
    Lowest (((r 14).toNat,0)::scores (params r) xs 0) (y.1.toNat,y.2.toNat) := by
  obtain ⟨hl,_,planEq⟩ := planned_image p
  refine ⟨fun i => ⟨fun h => ((planEq i).mp h).1,fun h => (planEq i).mpr ⟨h,?_⟩⟩,
    minimum_image call hl hw⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt h)) fit

theorem radial_image {r xs y z e u} (p : Planned r xs e)
    (cut : Called pc_horizonEnd app_horizonEnd horizonEnd u z) (a : u 10 = r 10) (b : u 11 = r 11) (w : e = z.1)
    (call : ReadCall pc_rayScan app_rayScan (scan true) r xs y)
    (hw : ∀ w ∈ xs, w.toNat ≤ 20000001) :
    (∀ i, 0 < i → (i ≤ xs.length ↔ i*(r 13).toNat < 80000 ∧
      i*(r 13).toNat*(r 11).toNat+65136000 ≤ 10*(r 10).toNat)) ∧
    y.1.toNat = furthest (params r) xs 0 := by
  obtain ⟨hl,_,planEq⟩ := planned_image p
  refine ⟨?_,ray_image call hl hw⟩
  intro i hi
  have h := post horizonEnd_file.2.2 cut
  simp only [HorizonEndRule,a,b] at h
  rw [planEq,w,(h p.alt p.pos).2 _ (Nat.mul_pos hi p.stride)]
  have := p.alt
  omega
end GlideRV
