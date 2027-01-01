import rv32.glide.GridRun
import rv32.glide.FieldRun
import rv32.glide.RayRun
import rv32.glide.GridProof
import rv32.glide.Ground
open P4
namespace GlideRV.Bridge

theorem grid_image (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (inc : Grid.Installed code) (entry : s.pc = Grid.address) (aligned : Address s)
    (layout : Layout (Grid.context p σ code s)) (d : Grid.Domain (Grid.context p σ code s).input) :
    let c := Grid.context p σ code s
    ∃ (r : Grid.Record c.input) (t : State), Grid.Returned c Grid.steps r t ∧ Grid.Locations r := by
  obtain ⟨r,t,h⟩ := Grid.grid_image p σ code s inc entry aligned layout
  exact ⟨r,t,h,Grid.locations r d⟩

theorem reach_image (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (inc : Ray.Installed code) (entry : s.pc = Ray.address) (aligned : Address s)
    (layout : Layout (Ray.context p σ code s)) (xs : List W)
    (samples : Ray.Extent (Ray.context p σ code s) xs) (d : RouteDomain (Ray.context p σ code s).input xs) :
    let c := Ray.context p σ code s
    ∃ (r : Ray.Record c.input xs) (t : State),
      Ray.Returned c (Ray.steps xs.length) r t ∧ xs.length < 80000 ∧
      r.reach.1.toNat = furthest (config c.input) xs 0 ∧
      r.reach.1.toNat = ((labels (config c.input) xs 0).foldr Horizon.rayStep 0).toNat := by
  obtain ⟨r,t,h⟩ := Ray.ray_image p σ code s inc entry aligned layout xs samples
  exact ⟨r,t,h,ray_result samples d r⟩

theorem clearance_image (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (inc : Field.Installed code) (entry : s.pc = Field.address) (aligned : Address s)
    (layout : Layout (Field.context p σ code s)) (xs : List W)
    (samples : Samples (Field.context p σ code s) xs) (d : FieldDomain (Field.context p σ code s).input xs) :
    let c := Field.context p σ code s
    ∃ (r : Field.Record c.input xs) (t : State),
      Field.Returned c (Field.steps xs.length) r t ∧ Judgement c.input xs r := by
  obtain ⟨r,t,h⟩ := Field.field_image p σ code s inc entry aligned layout xs samples
  exact ⟨r,t,h,field_result samples d r⟩
end GlideRV.Bridge
