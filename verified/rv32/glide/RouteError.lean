import rv32.glide.Envelope
import rv32.glide.Trip
namespace GlideRV.Bridge
open GlideRV.Stream
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000

-- Ideal arithmetic at the same sampled locations, retaining the same
-- discrete air model. Positions are milli-NM. Zero denotes arrival only.
def locations (stride : Nat) : List W → Nat → List (W × Nat)
  | [], _ => []
  | x::xs,d => (x,d+stride)::locations stride xs (d+stride)

structure Comparison (p : Profile) where
  k : Nat
  positive : 0 < k
  height : Nat
  turn : Nat
  speed : Nat
  after : Nat
  rate : Nat
  reserve : Nat
  distance : Nat
  ground : Nat → Nat
  altitude : Down k p.a.altitude.toNat height
  bank : Debit k turn p.a.bank (10000*p.a.ratio.toNat)
  pitch : Debit k speed p.a.pitch 1000000
  balance : after + 100*(turn+speed) = height
  glide : Debit k rate (607612*p.a.tas.toNat) (p.a.ratio.toNat*p.a.ground)
  allowance : Up k p.a.reserve.toNat reserve
  elevation : Up k p.ground.toNat (ground 0)
  arrival : Up k p.d.toNat distance
  terrain : ∀ w d, (w,d) ∈ locations (p.r 13).toNat p.xs 0 →
    w.toNat ≤ 20000000 ∧ Up k w.toNat (ground d)

variable {p : Profile}
def Comparison.ideal (a : Comparison p) (row : Row) :=
  let d := if row.2 = 0 then a.distance else row.2*a.k
  let due := min d (2000*a.k)*a.reserve
  let amount := if row.2 = 0 then due else min due (600000*(a.k*a.k))
  2000000000*(a.k*a.k)+20*(a.after*a.k) -
    (20*(a.ground row.2*a.k)+2*(d*a.rate)+amount)

def allowance (p : Profile) :=
  4040+2*(p.d.toNat+p.w.1.toNat)+min p.d.toNat 2000+p.a.reserve.toNat

private theorem enumerate (c : Config) (q : Row) (xs : List W) (base : Nat)
    (pos : 0 < c.stride) (h : q ∈ scores c xs base) :
    ∃ w d, (w,d) ∈ locations c.stride xs base ∧ q = score c d w ∧
      base < d ∧ d ≤ base+xs.length*c.stride := by
  induction xs generalizing base with
  | nil => contradiction
  | cons x xs ih =>
    rw [scores,List.mem_cons] at h
    rw [locations,List.length_cons,Nat.add_mul,Nat.one_mul]
    rcases h with rfl|h
    · exact ⟨x,base+c.stride,List.mem_cons_self,rfl,by omega,by omega⟩
    obtain ⟨w,d,m,eq,lo,hi⟩ := ih (base+c.stride) h
    exact ⟨w,d,List.mem_cons_of_mem _ m,eq,by omega,by omega⟩

private theorem sample_error (c : Config) (w : W) (d k A G V R : Nat)
    (fit : d*c.v ≤ 750000000) (known : w.toNat ≤ 20000000)
    (low : c.a*k ≤ A) (high : A ≤ c.a*k+201*k)
    (g : Up k w.toNat G) (v : Up k c.v V) (r : Up k c.r R) :
    let b := (score c d w).1*(k*k)
    let ideal := 2000000000*(k*k)+20*(A*k) -
      (20*(G*k)+2*((d*k)*V)+min (min (d*k) (2000*k)*R) (600000*(k*k)))
    b ≤ ideal ∧ ideal ≤ b+(4040+2*(d+c.v)+min d 2000+c.r)*(k*k) := by
  have eq : (score c d w).1 + (20*w.toNat+2*(d*c.v)) + min (min d 2000*c.r) 600000 =
      2000000000+20*c.a := by
    simp only [score,ite_eq_left known,spaceAt,heightAt,ask];omega
  have clip (u v k : Nat) : min u v*k = min (u*k) (v*k) := by
    rcases Nat.le_total u v with h|h
    · rw [Nat.min_eq_left h,Nat.min_eq_left (Nat.mul_le_mul_right k h)]
    · rw [Nat.min_eq_right h,Nat.min_eq_right (Nat.mul_le_mul_right k h)]
  have bal : ((score c d w).1 + (20*w.toNat+2*(d*c.v)) + min (min d 2000*c.r) 600000)*(k*k) =
      (2000000000+20*c.a)*(k*k) := congrArg (· * (k*k)) eq
  simp only [Nat.add_mul,Nat.mul_assoc 20,Nat.mul_assoc 2 (d*c.v)] at bal
  rw [clip (min d 2000*c.r)] at bal
  have al := Nat.mul_le_mul_right k low
  have ah := Nat.mul_le_mul_right k high
  have gl := Nat.mul_le_mul_right k g.1
  have gh := Nat.mul_le_mul_right k g.2
  simp only [Nat.add_mul,Nat.mul_assoc] at al ah gl gh
  have dist : Up k d (d*k) := ⟨Nat.le_refl _,by omega⟩
  have loss := product_error dist v
  have due := product_error (cap_error dist 2000) r
  simp only [Nat.add_mul] at loss due
  dsimp only
  simp only [Nat.add_mul,Nat.mul_assoc 2]
  omega

def entries (p : Profile) := (p.arrival.1.toNat,0)::scores (params p.r) p.xs 0

theorem all_errors (a : Comparison p) :
    Bounded (entries p) (a.k*a.k) (allowance p*(a.k*a.k)) a.ideal := by
  intro row member
  rw [entries,List.mem_cons] at member
  rcases member with rfl|member
  · obtain ⟨x,call,args⟩ := p.pointCall
    simp at args
    have g := a.elevation
    have d := a.arrival
    obtain ⟨dist,fit,ground⟩ := p.fit
    rw [←args.2.2.1] at d dist fit
    rw [←args.2.2.2.1] at g ground
    have h := flight_bound p.flight call
      ⟨args.1,args.2.1,args.2.2.2.2.1,args.2.2.2.2.2⟩ ground dist fit a.k a.height a.turn
      a.speed a.after _ _ a.rate a.reserve a.positive a.altitude a.bank a.pitch a.balance
      a.glide g d a.allowance
    rw [args.2.2.1] at h
    simp only [ErrorBand] at h
    simp only [Comparison.ideal,ite_true,allowance]
    omega
  · have stride : 0 < (params p.r).stride := p.planner.stride
    obtain ⟨w,d,atD,rfl,positive,bound⟩ := enumerate _ _ _ _ stride member
    obtain ⟨known,g⟩ := a.terrain w d atD
    obtain ⟨stop,limit⟩ := ((planned_image p.planner).2.2 _).mp (Nat.le_refl _)
    have le : d ≤ p.xs.length*(p.r 13).toNat := by simpa [params] using bound
    have fit := Nat.le_trans (Nat.mul_le_mul_right (p.r 11).toNat le) limit
    have dl : d ≤ p.d.toNat := by
      rw [p.cutoff] at stop
      split at stop <;> omega
    obtain ⟨low,high,rate⟩ := start_error p.flight a.k a.height a.turn a.speed a.after
      a.rate a.altitude a.bank a.pitch a.balance a.glide
    obtain ⟨u,v,r,_⟩ := p.wires
    rw [←u] at low high
    rw [←v] at rate
    have res := a.allowance
    rw [←r] at res
    have band := sample_error (params p.r) w d a.k a.after _ _ _ fit known low high g rate res
    have budget : (4040+2*(d+(params p.r).v)+min d 2000+(params p.r).r)*(a.k*a.k) ≤
        allowance p*(a.k*a.k) := by
      apply Nat.mul_le_mul_right
      simp only [allowance,params,v,r]
      omega
    have second := Nat.le_trans band.2 (Nat.add_le_add_left budget _)
    have id : (score (params p.r) d w).2 ≠ 0 := Nat.ne_of_gt positive
    simp only [Comparison.ideal,ite_eq_right id]
    exact ⟨band.1,second⟩

-- The bound is for the value actually read from packet word 7. The
-- witness need not minimize the ideal score at the same distance.
theorem route_error {platform σ code} {j : Trip platform σ code} (h : Derived j p)
    (a : Comparison p) :
    ∃ m : W, j.score = some m ∧
      (∀ row ∈ entries p, m.toNat*(a.k*a.k) ≤ a.ideal row) ∧
      ∃ row ∈ entries p, a.ideal row ≤ (m.toNat+allowance p)*(a.k*a.k) := by
  obtain ⟨lower,row,member,upper⟩ := minimum_bound p _ _ _ (all_errors a)
  exact ⟨p.out.1,h.result,lower,row,member,by rw [Nat.add_mul];exact upper⟩
end GlideRV.Bridge
