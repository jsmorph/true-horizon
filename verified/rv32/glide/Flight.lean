import rv32.glide.Accuracy
import rv32.glide.Route
namespace GlideRV
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

-- No assumptions on unused argument or scratch registers.
def On (pc : W) (bytes : List UInt8) (ops : body) (args : List W) (y : Pair) :=
  ∃ x, Called pc bytes ops x y ∧ [x 10,x 11,x 12,x 13,x 14,x 15,x 16].take args.length = args

theorem ceil_error (n d b : Nat) (hd : 0 < d) (hb : b = (n+d-1)/d) :
    n ≤ b*d ∧ b*d < n+d := by
  have z := Nat.mod_add_div (n+d-1) d
  have w := Nat.mod_lt (n+d-1) hd
  rw [← hb,Nat.mul_comm d] at z
  omega

-- Each numerator and denominator specifies an unrounded physical debit
-- in feet for the rational coefficients of this model.
def Debit (k T n d : Nat) := d*T = n*k
theorem debit_error {n d b k T : Nat} (hd : 0 < d)
    (hb : b = (n+d-1)/d) (h : Debit k T n d) : Up k b T := by
  obtain ⟨l,u⟩ := ceil_error _ _ _ hd hb
  unfold Debit at h
  have lower := Nat.mul_le_mul_right k l
  have upper := Nat.mul_le_mul_right k (Nat.le_of_lt u)
  rw [← h,Nat.mul_comm b,Nat.mul_assoc] at lower
  rw [Nat.add_mul,← h,Nat.mul_comm b,Nat.mul_assoc,← Nat.mul_add] at upper
  exact ⟨Nat.le_of_mul_le_mul_left lower hd,Nat.le_of_mul_le_mul_left upper hd⟩

structure Air where
  speed : W
  initial : W
  turn : W
  ratio : W
  altitude : W
  tas : W
  cross : W
  forward : W
  head : W
  tail : W
  reserve : W
  valid : speed.toNat ≤ 300 ∧ initial.toNat ≤ speed.toNat ∧ turn.toNat ≤ 180 ∧
    400 ≤ ratio.toNat ∧ ratio.toNat ≤ 6000 ∧ altitude.toNat ≤ 20000000 ∧
    tas.toNat ≤ 3000 ∧ cross.toNat ≤ 10000 ∧ forward.toNat ≤ 10000 ∧
    head.toNat ≤ 10000 ∧ tail.toNat ≤ 10000 ∧ reserve.toNat ≤ 5000

def Air.bank (a : Air) := 3569*a.turn.toNat*a.speed.toNat*a.speed.toNat
def Air.pitch (a : Air) :=
  (a.speed.toNat*a.speed.toNat-a.initial.toNat*a.initial.toNat)*44271
def Air.ground (a : Air) := a.forward.toNat+a.tail.toNat-a.head.toNat
def Air.accept (a : Air) :=
  let v := a.tas.toNat
  let f := a.forward.toNat
  let c := a.cross.toNat
  c < v ∧ f*f+c*c ≤ v*v ∧ v*v < (f+1)*(f+1)+c*c ∧
    a.head.toNat < f+a.tail.toNat ∧ v < 50*a.ground

structure Solve (a : Air) (s w : Pair) where
  loss : Pair
  wc : On pc_wind app_wind wind [a.tas,a.cross,a.forward,a.head,a.tail,a.ratio] w
  cc : On pc_costs app_costs costs [a.speed,a.initial,a.turn,a.ratio] loss
  sc : On pc_start app_start start [a.altitude,loss.1,loss.2] s
  useRate : 0 < w.1.toNat ∧ w.1.toNat ≤ 50000
  useStart : s.1.toNat ≤ 20000000

theorem solve_image {a s w} (q : Solve a s w) :
    a.accept ∧ w.2.toNat = a.ground ∧
    w.1.toNat = (607612*a.tas.toNat+a.ratio.toNat*a.ground-1)/(a.ratio.toNat*a.ground) ∧
    q.loss.1.toNat = (a.bank+10000*a.ratio.toNat-1)/(10000*a.ratio.toNat) ∧
    q.loss.2.toNat = (a.pitch+1000000-1)/1000000 ∧
    s.1.toNat+100*(q.loss.1.toNat+q.loss.2.toNat) = a.altitude.toNat := by
  obtain ⟨hv,hw,ht,lo,hi,ha,t,c,f,h,j,_⟩ := a.valid
  obtain ⟨x,hx,ax⟩ := q.wc
  obtain ⟨y,hy,ay⟩ := q.cc
  obtain ⟨z,hz,az⟩ := q.sc
  simp at ax ay az
  have windEq := post wind_file.2.2 hx
  have costEq := post costs_file.2.2 hy
  have startEq := post start_file.2.2 hz
  simp only [WindRule,ax] at windEq
  simp only [CostsRule,ay] at costEq
  simp only [StartRule,az] at startEq
  specialize windEq t c f h j lo hi
  obtain ⟨bank,pitch,bound⟩ := costEq hv hw ht lo hi
  specialize startEq ha (by omega)
  split at windEq
  · rename_i ok
    refine ⟨ok,windEq.2,windEq.1,bank,?_,?_⟩
    · rw [show a.pitch+1000000-1 = a.pitch+999999 by omega];exact pitch
    · have := q.useStart
      split at startEq <;> omega
  · have nz := q.useRate.1
    rw [windEq] at nz
    contradiction

theorem start_error {a s w} (q : Solve a s w) (k H T E A V : Nat)
    (h : Down k a.altitude.toNat H) (t : Debit k T a.bank (10000*a.ratio.toNat))
    (e : Debit k E a.pitch 1000000) (bal : A+100*(T+E) = H)
    (v : Debit k V (607612*a.tas.toNat) (a.ratio.toNat*a.ground)) :
    s.1.toNat*k ≤ A ∧ A ≤ s.1.toNat*k+201*k ∧ Up k w.1.toNat V := by
  obtain ⟨ok,_,rate,bank,pitch,total⟩ := solve_image q
  have ratio := a.valid.2.2.2.1
  have pos : 0 < a.ground := by have := ok.2.2.2.2;omega
  have turn := debit_error (by omega) bank t
  have energy := debit_error (by decide) pitch e
  have eq := congrArg (· * k) total
  simp only [Nat.add_mul,Nat.mul_assoc 100,Nat.mul_add] at eq
  unfold Up at turn energy
  unfold Down at h
  exact ⟨by omega,by omega,debit_error (Nat.mul_pos (by omega) pos) rate v⟩

theorem flight_bound {a s w x y} (q : Solve a s w) (call : Called pc_point app_point point x y)
    (wiring : x 10 = s.1 ∧ x 11 = w.1 ∧ x 14 = a.reserve ∧ x 15 = 1 ∧ x 16 = 1)
    (hg : (x 13).toNat ≤ 20000000) (hd : (x 12).toNat ≤ 80000)
    (hl : (x 12).toNat*w.1.toNat ≤ 750000000)
    (k H T E A G D V R : Nat) (hk : 0 < k)
    (h : Down k a.altitude.toNat H) (t : Debit k T a.bank (10000*a.ratio.toNat))
    (e : Debit k E a.pitch 1000000) (bal : A+100*(T+E) = H)
    (v : Debit k V (607612*a.tas.toNat) (a.ratio.toNat*a.ground))
    (g : Up k (x 13).toNat G) (d : Up k (x 12).toNat D) (r : Up k a.reserve.toNat R) :
    ErrorBand k s.1.toNat (x 13).toNat (x 12).toNat w.1.toNat a.reserve.toNat
      y.1.toNat A G D V R := by
  obtain ⟨al,ah,vl⟩ := start_error q k H T E A V h t e bal v
  have bound := arrival_bound call (by rw [wiring.2.2.2.1];rfl) (by rw [wiring.2.2.2.2];rfl)
  simp only [wiring] at bound
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hr⟩ := a.valid
  exact bound q.useStart hg hd q.useRate.2 hr hl k A G D V R hk al ah g d vl r
end GlideRV
