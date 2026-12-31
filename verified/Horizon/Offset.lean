module
public import Std
@[expose] public section
namespace Horizon

-- Offset and drift covariance in squared millidegrees (time in seconds).
-- Pcross starts at zero. This scalar model preserves its nonnegative sign.
-- Return numerators in order P, Pcross, Prate, with common denominator P + R.
def updateCov (p c u r learn : UInt64) : UInt64 × UInt64 × UInt64 :=
  (p*r, c*r, (p+r)*u - (if learn = 1 then c*c else 0))

def Posterior (p c u r l : Nat) (y : UInt64 × UInt64 × UInt64) : Prop :=
  y.1.toNat = p*r ∧ y.2.1.toNat = c*r ∧
  y.2.2.toNat + (if l = 1 then c*c else 0) = (p+r)*u ∧
  y.2.1.toNat*y.2.1.toNat ≤ y.1.toNat*y.2.2.toNat ∧
  (0 < p → 0 < y.1.toNat)

theorem posterior_spec (p c u r l : UInt64)
    (hp : p.toNat ≤ 10000000000) (hc : c.toNat ≤ 20000000)
    (hu : u.toNat ≤ 1000000) (hr : r.toNat ≤ 500000000)
    (pos : 0 < r.toNat) (psd : c.toNat*c.toNat ≤ p.toNat*u.toNat) :
    Posterior p.toNat c.toNat u.toNat r.toNat l.toNat (updateCov p c u r l) := by
  have prod (a b : UInt64) (e : a.toNat*b.toNat < 2^64) :
      (a*b).toNat = a.toNat*b.toNat := by rw [UInt64.toNat_mul,Nat.mod_eq_of_lt e]
  have a := prod p r (Nat.lt_of_le_of_lt (Nat.mul_le_mul hp hr) (by decide))
  have b := prod c r (Nat.lt_of_le_of_lt (Nat.mul_le_mul hc hr) (by decide))
  have e := prod c c (Nat.lt_of_le_of_lt (Nat.mul_le_mul hc hc) (by decide))
  have sum : (p+r).toNat = p.toNat+r.toNat := by rw [UInt64.toNat_add]; omega
  have d := prod (p+r) u (Nat.lt_of_le_of_lt (Nat.mul_le_mul
    (show (p+r).toNat ≤ 10500000000 by omega) hu) (by decide))
  rw [sum,Nat.add_mul] at d
  let q := if l = 1 then c*c else (0 : UInt64)
  have hq : q.toNat = if l.toNat = 1 then c.toNat*c.toNat else 0 := by
    simp only [q,apply_ite UInt64.toNat,← UInt64.toNat_inj,e,UInt64.reduceToNat]
  have qle : q.toNat ≤ p.toNat*u.toNat := by rw [hq]; split <;> omega
  have le : q ≤ (p+r)*u := UInt64.le_iff_toNat_le.mpr (by omega)
  have bot : ((p+r)*u-q).toNat + q.toNat = p.toNat*u.toNat + r.toNat*u.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ le]; omega
  have low : r.toNat*u.toNat ≤ ((p+r)*u-q).toNat := by omega
  simp only [Posterior,updateCov,a,b]
  refine ⟨trivial,trivial,?_,?_,fun h => Nat.mul_pos h pos⟩
  · rw [← hq,Nat.add_mul]; exact bot
  · calc
      _ = (c.toNat*c.toNat)*(r.toNat*r.toNat) := by ac_rfl
      _ ≤ (p.toNat*u.toNat)*(r.toNat*r.toNat) := Nat.mul_le_mul_right _ psd
      _ = (p.toNat*r.toNat)*(r.toNat*u.toNat) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ low

-- dt in ms. Return exact numerators over 1000000, 1000, 2000 respectively.
def predictCov (p c u q t : UInt64) : UInt64 × UInt64 × UInt64 :=
  (1000000*(p+q)+2000*t*c+t*t*u, 1000*c+t*u, 2000*u+t)

def Prediction (p c u q t : Nat) (y : UInt64 × UInt64 × UInt64) : Prop :=
  y.1.toNat = 1000000*(p+q)+2000*t*c+t*t*u ∧
  y.2.1.toNat = 1000*c+t*u ∧ y.2.2.toNat = 2000*u+t ∧
  2000*(y.2.1.toNat*y.2.1.toNat) ≤ y.1.toNat*y.2.2.toNat

theorem predict_spec (p c u q t : UInt64) (hp : p.toNat ≤ 10000000000)
    (hc : c.toNat ≤ 20000000) (hu : u.toNat ≤ 1000000)
    (hq : q.toNat ≤ 1000000000) (ht : t.toNat ≤ 10000)
    (psd : c.toNat*c.toNat ≤ p.toNat*u.toNat) :
    Prediction p.toNat c.toNat u.toNat q.toNat t.toNat (predictCov p c u q t) := by
  have a := Nat.mul_le_mul (Nat.mul_le_mul_left 2000 ht) hc
  have b := Nat.mul_le_mul (Nat.mul_le_mul ht ht) hu
  have d := Nat.mul_le_mul ht hu
  have e := Nat.mul_le_mul ht ht
  have x : (1000000*(p+q)+2000*t*c+t*t*u).toNat =
      1000000*(p.toNat+q.toNat)+2000*t.toNat*c.toNat+t.toNat*t.toNat*u.toNat := by
    simp only [UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat,
      Nat.mod_eq_of_lt (show 2000*t.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (show t.toNat*t.toNat < 2^64 by omega)]
    omega
  have y : (1000*c+t*u).toNat = 1000*c.toNat+t.toNat*u.toNat := by
    simp only [UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat]; omega
  have z : (2000*u+t).toNat = 2000*u.toNat+t.toNat := by
    simp only [UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat]; omega
  simp only [Prediction,predictCov,x,y,z]
  refine ⟨trivial,trivial,trivial,?_⟩
  have bound (i j k v w : Nat) (h : j*j ≤ i*k) :
      2000*((1000*j+w*k)*(1000*j+w*k)) ≤
        (1000000*(i+v)+2000*w*j+w*w*k)*(2000*k+w) := by
    have scale := Nat.mul_le_mul_left 2000000000 h
    grind
  exact bound _ _ _ _ _ psd

-- Rate in millidegrees/s biased by 500. The caller supplies sign and
-- magnitude of the wrapped innovation from the accepted observation.
def driftRate (rate mag neg c den learn : UInt64) : UInt64 :=
  let step := if learn = 1 then mag*c/den else 0
  if neg = 1 then (if rate < step then 0 else rate-step)
  else if 1000 < rate+step then 1000 else rate+step

def DriftModel (v m n c d l y : Nat) : Prop :=
  let k := if l = 1 then m*c/d else 0
  y = (if n = 1 then v-k else min 1000 (v+k)) ∧ y ≤ 1000

theorem drift_spec (v m n c d l : UInt64) (hv : v.toNat ≤ 1000)
    (hm : m.toNat ≤ 180000) (hc : c.toNat ≤ 20000000) (_hd : 0 < d.toNat) :
    DriftModel v.toNat m.toNat n.toNat c.toNat d.toNat l.toNat (driftRate v m n c d l).toNat := by
  let k := if l = 1 then m*c/d else 0
  have bp := Nat.mul_le_mul hm hc
  have hk : k.toNat = if l.toNat = 1 then m.toNat*c.toNat/d.toNat else 0 := by
    simp only [k,apply_ite UInt64.toNat,← UInt64.toNat_inj,UInt64.reduceToNat,UInt64.toNat_div,
      UInt64.toNat_mul,Nat.mod_eq_of_lt (show m.toNat*c.toNat < 2^64 by omega)]
  have bk : k.toNat ≤ 3600000000000 := by
    have := Nat.div_le_self (m.toNat*c.toNat) d.toNat
    rw [hk]; split <;> omega
  have add : (v+k).toNat = v.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
  change DriftModel _ _ _ _ _ _ (if n = 1 then (if v < k then 0 else v-k)
    else if 1000 < v+k then 1000 else v+k).toNat
  simp only [DriftModel,← hk]
  have same : n = 1 ↔ n.toNat = 1 := by rw [← UInt64.toNat_inj]; rfl
  simp only [same]
  by_cases h : n.toNat = 1
  · simp only [h,ite_true]
    split
    · rename_i e; have := UInt64.lt_iff_toNat_lt.mp e; simp; omega
    · rename_i e
      have le : k ≤ v := by
        simp only [UInt64.lt_iff_toNat_lt] at e
        rw [UInt64.le_iff_toNat_le]; omega
      rw [UInt64.toNat_sub_of_le _ _ le]; omega
  · simp only [h,ite_false,apply_ite UInt64.toNat,UInt64.lt_iff_toNat_lt,UInt64.reduceToNat,add]
    split <;> omega

-- Feed exact numerators into the next step with outward diagonal
-- rounding and inward cross rounding. Denominators may differ.
def covUp (a d : UInt64) : UInt64 := (a+(d-1))/d

def roundCov (a b c d e f : UInt64) : UInt64 × UInt64 × UInt64 :=
  (covUp a d,b/e,covUp c f)

def UpperCov (a d z : Nat) : Prop := a ≤ z*d ∧ z*d < a+d

theorem cov_up_spec (a d : UInt64) (ha : a.toNat ≤ 6000000000000000000)
    (hd : 0 < d.toNat) (bd : d.toNat ≤ 11000000000) :
    UpperCov a.toNat d.toNat (covUp a d).toNat := by
  have le : 1 ≤ d := by simp [UInt64.le_iff_toNat_le]; omega
  have val : (a+(d-1)).toNat = a.toNat+d.toNat-1 := by
    simp only [UInt64.toNat_add,UInt64.toNat_sub_of_le _ _ le,UInt64.reduceToNat]; omega
  rw [covUp,UInt64.toNat_div,val]
  have := Nat.div_add_mod' (a.toNat+d.toNat-1) d.toNat
  have := Nat.mod_lt (a.toNat+d.toNat-1) hd
  unfold UpperCov
  omega

def RoundModel (a b c d e f : Nat) (z : UInt64 × UInt64 × UInt64) : Prop :=
  UpperCov a d z.1.toNat ∧ z.2.1.toNat = b/e ∧ UpperCov c f z.2.2.toNat ∧
  (b*b*(d*f) ≤ a*c*(e*e) → z.2.1.toNat*z.2.1.toNat ≤ z.1.toNat*z.2.2.toNat)

theorem round_spec (a b c d e f : UInt64) (ha : a.toNat ≤ 6000000000000000000)
    (hc : c.toNat ≤ 6000000000000000000) (hd : 0 < d.toNat) (he : 0 < e.toNat)
    (hf : 0 < f.toNat) (bd : d.toNat ≤ 11000000000) (bf : f.toNat ≤ 11000000000) :
    RoundModel a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat (roundCov a b c d e f) := by
  have left := cov_up_spec a d ha hd bd
  have right := cov_up_spec c f hc hf bf
  refine ⟨left,UInt64.toNat_div _ _,right,?_⟩
  intro psd
  have low : (b/e).toNat*e.toNat ≤ b.toNat := by
    rw [UInt64.toNat_div]; exact Nat.div_mul_le_self _ _
  have preserve (i j k x y z l m n : Nat) (p : 0 < x) (q : 0 < y) (r : 0 < z)
      (u : i ≤ l*x) (v : m*y ≤ j) (w : k ≤ n*z) (h : j*j*(x*z) ≤ i*k*(y*y)) :
      m*m ≤ l*n := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos p r) (Nat.mul_pos q q))
    calc
      _ = (m*y)*(m*y)*(x*z) := by ac_rfl
      _ ≤ j*j*(x*z) := Nat.mul_le_mul_right _ (Nat.mul_le_mul v v)
      _ ≤ i*k*(y*y) := h
      _ ≤ l*x*(n*z)*(y*y) := Nat.mul_le_mul_right _ (Nat.mul_le_mul u w)
      _ = _ := by ac_rfl
  exact preserve _ _ _ _ _ _ _ _ _ hd he hf left.1 low right.1 psd

end Horizon
