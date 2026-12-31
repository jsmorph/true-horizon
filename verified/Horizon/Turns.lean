module
public import Std
@[expose] public section
namespace Horizon

-- Milliknots, unsigned sine magnitude and 1+cosine in parts per million.
-- tan(change/2) = |sin(change)| / (1+cos(change)).
-- At and beyond 120 degrees use the capped tangent, sqrt(3) to six places.
def turnLead (speed sine den : UInt64) : UInt64 :=
  let v := if speed < 60000 then 60000 else speed
  if den ≤ 500000 then v*2000*1732051/377000000
  else v*2000*sine/(377*den)

def LeadModel (v s d y : Nat) : Prop :=
  let num := if d ≤ 500000 then 1732051 else s
  let den := if d ≤ 500000 then 1000000 else d
  y = (max 60000 v)*2000*num/(377*den) ∧ y ≤ 11000000

theorem turn_lead_spec (v s d : UInt64) (hv : v.toNat ≤ 1000000) (hs : s.toNat ≤ 1000000)
    (hd : d.toNat ≤ 2000000) : LeadModel v.toNat s.toNat d.toNat (turnLead v s d).toNat := by
  let t := if v < 60000 then (60000 : UInt64) else v
  have eq : t.toNat = max 60000 v.toNat := by
    simp only [t,apply_ite UInt64.toNat,UInt64.lt_iff_toNat_lt,UInt64.reduceToNat]
    split <;> omega
  have h : (t*2000).toNat = max 60000 v.toNat * 2000 := by
    simp only [UInt64.toNat_mul,UInt64.reduceToNat]; omega
  change LeadModel _ _ _ (if d ≤ 500000 then t*2000*1732051/377000000 else t*2000*s/(377*d)).toNat
  unfold LeadModel
  by_cases low : d.toNat ≤ 500000
  · simp only [UInt64.le_iff_toNat_le,UInt64.reduceToNat,low,ite_true,UInt64.toNat_div]
    rw [UInt64.toNat_mul,h]
    simp only [UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (show max 60000 v.toNat * 2000 * 1732051 < 2^64 by omega)]
    constructor <;> omega
  · have bd := Nat.mul_le_mul (show (max 60000 v.toNat)*2000 ≤ 2000000000 by omega) hs
    simp only [UInt64.le_iff_toNat_le,UInt64.reduceToNat,low,ite_false,UInt64.toNat_div]
    rw [UInt64.toNat_mul,h,UInt64.toNat_mul]
    simp only [UInt64.reduceToNat,Nat.mod_eq_of_lt (show 377*d.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (show max 60000 v.toNat * 2000 * s.toNat < 2^64 by omega)]
    refine ⟨trivial, Nat.le_of_lt_succ ?_⟩
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    omega

-- The coded length takes priority, otherwise use elapsed minutes
-- (thousandths) at the same protected speed as the turn radius.
def holdSize (speed distance minutes : UInt64) : UInt64 × UInt64 :=
  let v := if speed < 60000 then 60000 else speed
  (if distance = 0 then minutes*v/60 else distance,v*4000/377)

def HoldSizeModel (v d t : Nat) (p : UInt64 × UInt64) : Prop :=
  p.1.toNat = (if d = 0 then t * max 60000 v / 60 else d) ∧
  p.2.toNat = max 60000 v * 4000 / 377 ∧ p.1.toNat ≤ 200000000 ∧ p.2.toNat ≤ 11000000

theorem hold_size_spec (v d t : UInt64) (hv : v.toNat ≤ 1000000) (hd : d.toNat ≤ 200000000)
    (ht : t.toNat ≤ 12000) : HoldSizeModel v.toNat d.toNat t.toNat (holdSize v d t) := by
  let w := if v < 60000 then (60000 : UInt64) else v
  have eq : w.toNat = max 60000 v.toNat := by
    simp only [w,apply_ite UInt64.toNat,UInt64.lt_iff_toNat_lt,UInt64.reduceToNat]
    split <;> omega
  have e : d = 0 ↔ d.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have bd := Nat.mul_le_mul ht (show w.toNat ≤ 1000000 by omega)
  change HoldSizeModel _ _ _ (if d = 0 then t*w/60 else d,w*4000/377)
  simp only [HoldSizeModel,apply_ite UInt64.toNat,e,UInt64.toNat_div,UInt64.toNat_mul,
    UInt64.reduceToNat,← eq,Nat.mod_eq_of_lt (show w.toNat*4000 < 2^64 by omega),
    Nat.mod_eq_of_lt (show t.toNat*w.toNat < 2^64 by omega)]
  split <;> simp only [true_and] <;> omega

-- Reflect the inbound projections around the outbound endpoint. Use
-- the same course frame for both legs. Outbound values have bias 8e14.
def holdOut (course right cross remaining leg width : UInt64) : UInt64 × UInt64 × UInt64 :=
  let side := if right = 1 then 1200000000000000+width*1000000
    else 1200000000000000-width*1000000
  ((course+180000)%360000,side-cross,1200000000000000+leg*1000000-remaining)

def OutModel (a r x y l w : UInt64) (p : UInt64 × UInt64 × UInt64) : Prop :=
  p.1.toNat = (a.toNat+180000)%360000 ∧
  (if r = 1 then p.2.1.toNat+x.toNat = 1200000000000000+w.toNat*1000000
   else p.2.1.toNat+x.toNat+w.toNat*1000000 = 1200000000000000) ∧
  p.2.2.toNat+y.toNat = 1200000000000000+l.toNat*1000000

theorem hold_out_spec (a r x y l w : UInt64) (ha : a.toNat < 360000)
    (hx : x.toNat ≤ 800000000000000) (hy : y.toNat ≤ 800000000000000)
    (hl : l.toNat ≤ 200000000) (hw : w.toNat ≤ 11000000) :
    OutModel a r x y l w (holdOut a r x y l w) := by
  have e : (w*1000000).toNat = w.toNat*1000000 := by simp [UInt64.toNat_mul]; omega
  have f : (l*1000000).toNat = l.toNat*1000000 := by simp [UInt64.toNat_mul]; omega
  have le : w*1000000 ≤ 1200000000000000 := by rw [UInt64.le_iff_toNat_le,e]; simp; omega
  have k : x ≤ 1200000000000000-w*1000000 := by
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_sub_of_le _ _ le,e]; simp; omega
  have j : x ≤ 1200000000000000+w*1000000 := by
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_add,e]; simp only [UInt64.reduceToNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have i : y ≤ 1200000000000000+l*1000000 := by
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_add,f]; simp only [UInt64.reduceToNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [OutModel,holdOut]
  split <;> simp only [UInt64.toNat_sub_of_le _ _ k,UInt64.toNat_sub_of_le _ _ j,
    UInt64.toNat_sub_of_le _ _ i,UInt64.toNat_sub_of_le _ _ le,UInt64.toNat_mod,
    UInt64.toNat_add,e,f,UInt64.reduceToNat] <;> omega

end Horizon
