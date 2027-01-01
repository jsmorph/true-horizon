import rv32.glide.TerrainSpec
open GlideRV.Stream
namespace GlideRV.Bridge
set_option maxHeartbeats 2200000

def config (i : Regs) : Config :=
  ⟨(i 0).toNat,(i 1).toNat,(i 2).toNat,(i 3).toNat⟩

structure RouteDomain (i : Regs) (xs : List W) : Prop where
  alt : (i 0).toNat ≤ 20000000
  loss : (i 1).toNat ≤ 50000
  reserve : (i 2).toNat ≤ 5000
  stop : (i 4).toNat ≤ 80000
  heights : ∀ h ∈ xs, h.toNat ≤ 20000001

variable {c : Context} {xs : List W}

theorem connect (s : Samples c xs) (v : RouteDomain c.input xs) {y}
    (call : On pc_plan app_plan plan [c.input 4,c.input 3,c.input 1] y)
    (r : Regs) (args : r 10 = c.input 0 ∧ r 11 = c.input 1 ∧ r 12 = c.input 2 ∧
      r 13 = c.input 3) : Nonempty (Planned r xs (c.input 4)) := by
  have count := s.count call
  obtain ⟨x,h,e⟩ := call
  simp at e
  obtain ⟨a,b,d,g⟩ := args
  exact ⟨⟨x,y,h,e.1,e.2.1.trans g.symm,e.2.2.trans b.symm,count,s.stop,v.stop,
    by rw [a];exact v.alt,by rw [b];exact s.rate,by rw [b];exact v.loss,
    by rw [d];exact v.reserve,by rw [g];exact s.stride⟩⟩

theorem ray_result (s : Ray.Extent c xs) (v : RouteDomain c.input xs)
    (r : Ray.Record c.input xs) :
    xs.length < 80000 ∧ r.reach.1.toNat = furthest (config c.input) xs 0 ∧
    r.reach.1.toNat = ((labels (config c.input) xs 0).foldr Horizon.rayStep 0).toNat := by
  obtain ⟨x,call,args⟩ := r.scanCall
  simp at args
  have plan := r.planCall
  rw [s.computed r.cut] at plan
  obtain ⟨p⟩ := connect s.toSamples v plan x ⟨args.1,args.2.1,args.2.2.1,args.2.2.2.1⟩
  obtain ⟨limits,hi,_⟩ := planned_image p
  have eq : params x = config c.input := by simp only [params,config,args]
  rw [←eq]
  exact ⟨hi,ray_image call limits v.heights,ray_reference call limits v.heights⟩

structure FieldDomain (i : Regs) (xs : List W) : Prop extends RouteDomain i xs where
  distance : (i 5).toNat ≤ 80000
  fit : (i 5).toNat*(i 1).toNat ≤ 750000000
  ground : (i 6).toNat ≤ 20000000
  cutoff : (i 4).toNat = if (i 5).toNat > 250 then (i 5).toNat-250 else 1

def Judgement (i : Regs) (xs : List W) (r : Field.Record i xs) :=
  let height := 2000000000+20*(i 0).toNat
  let loss := 20*(i 6).toNat+2*((i 5).toNat*(i 1).toNat)+min (i 5).toNat 2000*(i 2).toNat
  xs.length < 80000 ∧ (∀ j, j ≤ xs.length ↔ j*(i 3).toNat < (i 4).toNat) ∧
  r.arrival.1.toNat+loss = height ∧
  Lowest ((r.arrival.1.toNat,0)::scores (config i) xs 0) (r.margin.1.toNat,r.margin.2.toNat) ∧
  (2000000000 ≤ r.margin.1.toNat ↔ loss ≤ 20*(i 0).toNat ∧ Clear (config i) xs 0) ∧
  (20000001 ∈ xs → r.margin.1 = 0)

theorem field_result (s : Samples c xs) (v : FieldDomain c.input xs)
    (r : Field.Record c.input xs) : Judgement c.input xs r := by
  obtain ⟨x,call,args⟩ := r.scanCall
  simp at args
  obtain ⟨p⟩ := connect s v.toRouteDomain r.planCall x
    ⟨args.1,args.2.1,args.2.2.1,args.2.2.2.1⟩
  obtain ⟨a,pointCall,e⟩ := r.pointCall
  simp at e
  have rule := post point_file.2.2 pointCall
  simp only [PointRule,e,UInt32.reduceToNat,↓reduceIte] at rule
  have eq := (rule v.alt v.loss v.distance v.ground v.reserve v.fit (by decide) (by decide)).1
  have fit : (c.input 4).toNat*(x 11).toNat ≤ 750000000 := by
    rw [args.2.1,v.cutoff]
    split
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) v.fit
    · rw [Nat.one_mul];have := v.loss;omega
  obtain ⟨grid,low⟩ := field_image p fit call v.heights
  have clear := clearance_image p call v.heights
  simp only [params,args] at grid low clear
  exact ⟨(planned_image p).2.1,grid,by omega,low,by rw [clear];exact and_congr_left' (by omega),
    gap_image p call v.heights⟩
end GlideRV.Bridge
