import rv32.glide.Latches
open P4 (sext)
namespace GlideRV
open GlideRV.Stream
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def ProjectionRule (r : Regs) (y : W × W) : Prop :=
  let m := (r 10).toNat
  let t := (r 11).toNat
  let s := (r 12).toNat
  m ≤ 4800000 → t ≤ 131072 → s ≤ 240 → (r 13).toNat ≤ 1 →
  let future := 4*m+t*s
  let baseline := 6400000+65536*s
  y = (flag (m ≥ 1600000 ∧ t < 65472 ∧ r 13 = 0 ∧ future < baseline),
       flag (future ≥ baseline+19200))

theorem projection_correct (r : Regs) (z : r 0 = 0) : ProjectionRule r (result projection r) := by
  let f := 4*r 10+r 11*r 12
  let b := 65536*r 12+6400000
  have eq : result projection r = ((1-bit (r 10) 1600000)*bit (r 11) 65472*
      (1-r 13)*bit f b,1-bit f (b+19200)) := by
    simp [result,projection,f,b,li,lt,rev,mul,sub,plus,evaluate,Op.write,Op.result,sext,z]
    rw [UInt32.mul_comm (r 10) 4];simp
  simp only [ProjectionRule,eq]
  intro hm ht hs ha
  have bound := Nat.mul_le_mul ht hs
  have fv : f.toNat = 4*(r 10).toNat+(r 11).toNat*(r 12).toNat := by
    simp only [f,UInt32.toNat_add,UInt32.toNat_mul,UInt32.reduceToNat];omega
  have bv : b.toNat = 6400000+65536*(r 12).toNat := by
    simp only [b,UInt32.toNat_add,UInt32.toNat_mul,UInt32.reduceToNat];omega
  have cv : (b+19200).toNat = b.toNat+19200 := by
    rw [UInt32.toNat_add];simp only [UInt32.reduceToNat];omega
  have mask : 1-r 13 = flag (r 13 = 0) := by
    rcases bin _ ha with a|a <;> simp [a,flag]
  have lt' (a b : W) : bit a b = flag (a.toNat < b.toNat) := by
    simp [bit,flag,UInt32.lt_iff_toNat_lt]
  rw [invert,invert,mask,lt',lt']
  simp only [both,and_assoc,cv,fv,bv,UInt32.reduceToNat]

def newMargin (a b dt : W) :=
  let d := select (bit dt 3000) dt 3000
  let e := 3000-d
  a/3000*e+b/3000*d+(a%3000*e+b%3000*d+2999*bit a b)/3000

def newTrend (last t m dt : W) :=
  let u := (t*(15000-dt)+dt*65536+7500)/15000
  let p := u*15+m*4+7
  let y := (p-last*4)*bit (last*4) p / 15
  select (bit y 131072) y 131072

theorem filter_eq (r : Regs) (z : r 0 = 0) : result filterStep r =
    (newMargin (r 10) (r 13) (r 14),newTrend (r 11) (r 12) (r 13) (r 14)) := by
  simp [result,filterStep,newMargin,newTrend,li,lt,cap,choose,select,mul,sub,plus,rem,div,
    evaluate,Op.write,Op.result,sext,z,remainder,quotient]

def smoothValue (a b t : Nat) := (a*(3000-t)+b*t+(if a < b then 2999 else 0))/3000
private theorem parts (a d : Nat) :
    a*d = a%3000*d + 3000*(a/3000*d) := by
  rw [← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]

private theorem weighted (a b d e : W)
    (ha : a.toNat ≤ 4800000) (hb : b.toNat ≤ 4800000)
    (hd : d.toNat ≤ 3000) (he : e.toNat = 3000-d.toNat) :
    (a/3000*e+b/3000*d+(a%3000*e+b%3000*d+2999*bit a b)/3000).toNat =
      smoothValue a.toNat b.toNat d.toNat := by
  have b1 := Nat.mul_le_mul (show a.toNat/3000 ≤ 1600 by omega) (show e.toNat ≤ 3000 by omega)
  have b2 := Nat.mul_le_mul (show b.toNat/3000 ≤ 1600 by omega) hd
  have b3 := Nat.mul_le_mul (show a.toNat%3000 ≤ 2999 by omega) (show e.toNat ≤ 3000 by omega)
  have b4 := Nat.mul_le_mul (show b.toNat%3000 ≤ 2999 by omega) hd
  unfold smoothValue
  rw [← he,parts a.toNat e.toNat,parts b.toNat d.toNat]
  simp only [UInt32.toNat_add,UInt32.toNat_mul,UInt32.toNat_div,UInt32.toNat_mod,UInt32.reduceToNat]
  rw [Nat.mod_eq_of_lt (show a.toNat/3000*e.toNat < 2^32 by omega),
      Nat.mod_eq_of_lt (show b.toNat/3000*d.toNat < 2^32 by omega),
      Nat.mod_eq_of_lt (show a.toNat%3000*e.toNat < 2^32 by omega),
      Nat.mod_eq_of_lt (show b.toNat%3000*d.toNat < 2^32 by omega)]
  simp only [bit,UInt32.lt_iff_toNat_lt]
  split <;> simp only [UInt32.reduceToNat] <;> omega

-- Round toward the current observation. Each positive time step
-- strictly decreases the distance to a stationary target until equality.
theorem progress (a b t : Nat) (lo : 0 < t) (hi : t ≤ 3000) :
    let m := smoothValue a b t
    (a < b → a < m ∧ m ≤ b) ∧ (b < a → b ≤ m ∧ m < a) ∧ (a = b → m = a) := by
  have eq (z : Nat) : z*(3000-t)+z*t = z*3000 := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hi]
  have ea := eq a
  have eb := eq b
  dsimp only [smoothValue]
  rcases Nat.lt_trichotomy a b with l|e|g
  · have i := Nat.mul_lt_mul_of_pos_right l lo
    have j := Nat.mul_le_mul_right (3000-t) (Nat.le_of_lt l)
    rw [ite_eq_left l];omega
  · subst b;rw [ite_eq_right (Nat.lt_irrefl _)];omega
  · have i := Nat.mul_lt_mul_of_pos_right g lo
    have j := Nat.mul_le_mul_right (3000-t) (Nat.le_of_lt g)
    rw [ite_eq_right (by omega : ¬a < b)];omega

def trendValue (last t m d : Nat) :=
  let u := (t*(15000-d)+d*65536+7500)/15000
  min ((u*15+m*4+7-last*4)/15) 131072

private theorem trend (last t m d : W) (hl : last.toNat ≤ 4800000) (ht : t.toNat ≤ 131072)
    (hm : m.toNat ≤ 4800000) (hd : d.toNat ≤ 5000) :
    (newTrend last t m d).toNat = trendValue last.toNat t.toNat m.toNat d.toNat := by
  let u := (t*(15000-d)+d*65536+7500)/15000
  let p := u*15+m*4+7
  have dt : (15000-d).toNat = 15000-d.toNat := by
    rw [UInt32.toNat_sub];simp only [UInt32.reduceToNat];omega
  have bound := Nat.mul_le_mul ht (show 15000-d.toNat ≤ 15000 by omega)
  have uv : u.toNat = (t.toNat*(15000-d.toNat)+d.toNat*65536+7500)/15000 := by
    simp only [u,UInt32.toNat_add,UInt32.toNat_div,UInt32.toNat_mul,dt,UInt32.reduceToNat]
    rw [Nat.mod_eq_of_lt (show t.toNat*(15000-d.toNat) < 2^32 by omega)];omega
  have pv : p.toNat = u.toNat*15+m.toNat*4+7 := by
    simp only [p,UInt32.toNat_add,UInt32.toNat_mul,UInt32.reduceToNat];omega
  have lv : (last*4).toNat = last.toNat*4 := by
    simp only [UInt32.toNat_mul,UInt32.reduceToNat];omega
  have diff : ((p-last*4)*bit (last*4) p).toNat = p.toNat-last.toNat*4 := by
    simp only [bit,UInt32.lt_iff_toNat_lt,lv]
    split
    · rw [UInt32.mul_one,UInt32.toNat_sub,lv];omega
    · rw [UInt32.mul_zero];simp only [UInt32.reduceToNat];omega
  unfold newTrend trendValue
  rw [lower,UInt32.toNat_div,diff,pv,uv];rfl

def FilterStepRule (r : Regs) (y : W × W) : Prop :=
  let a := (r 10).toNat
  let last := (r 11).toNat
  let t := (r 12).toNat
  let m := (r 13).toNat
  let d := (r 14).toNat
  a ≤ 4800000 → last ≤ 4800000 → t ≤ 131072 → m ≤ 4800000 → d ≤ 5000 →
  y.1.toNat = smoothValue a m (min d 3000) ∧ y.2.toNat = trendValue last t m d ∧
  y.1.toNat ≤ 4800000 ∧ y.2.toNat ≤ 131072

theorem filterStep_correct (r : Regs) (z : r 0 = 0) : FilterStepRule r (result filterStep r) := by
  simp only [FilterStepRule,filter_eq r z]
  intro ha hl ht hm hd
  let d := select (bit (r 14) 3000) (r 14) 3000
  have dv : d.toNat = min (r 14).toNat 3000 := by unfold d;rw [lower];rfl
  have dd : d.toNat ≤ 3000 := by omega
  have h := weighted (r 10) (r 13) d (3000-d) ha hm dd (by
    rw [UInt32.toNat_sub];simp only [UInt32.reduceToNat];omega)
  have tv := trend _ _ _ _ hl ht hm hd
  rw [← dv]
  refine ⟨h,tv,?_,by rw [tv];exact Nat.min_le_right _ _⟩
  change (newMargin (r 10) (r 13) (r 14)).toNat = smoothValue (r 10).toNat (r 13).toNat d.toNat at h
  rw [h]
  have bound1 := Nat.mul_le_mul_right (3000-d.toNat) ha
  have bound2 := Nat.mul_le_mul_right d.toNat hm
  unfold smoothValue;split <;> omega
def AlertRule (r : Regs) (y : W × W) : Prop :=
  y.1 = flag ((r 10).toNat < 1604800 ∨ 2 ≤ (r 11).toNat ∨ 2 ≤ (r 12).toNat) ∧
  y.2 = if 3 < (r 11).toNat then 2 else if 3 < (r 12).toNat then 1 else 0

theorem alert_correct (r : Regs) (z : r 0 = 0) : AlertRule r (result alert r) := by
  have e : result alert r =
      (1-(1-bit (r 10) 1604800)*(bit (r 11) 2*bit (r 12) 2),
       select (bit 3 (r 11)) 2 (bit 3 (r 12))) := by
    simp [result,alert,li,lt,rev,mul,sub,evaluate,Op.write,Op.result,sext,z,choose,select]
  rw [e]
  simp only [AlertRule,flag,bit,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]
  constructor
  · repeat' first | split | rfl | omega
  · split <;> simp
def ThresholdsRule (r : Regs) (y : W × W) : Prop :=
  (r 11).toNat ≤ 1 →
    y = (flag ((r 10).toNat ≥ if r 11 = 1 then 1600000 else 1601600),
         flag ((r 10).toNat ≥ 1603200))

theorem thresholds_correct (r : Regs) (z : r 0 = 0) :
    ThresholdsRule r (result thresholds r) := by
  intro h
  have e : result thresholds r =
      (1-bit (r 10) (select (r 11) 1600000 1601600),1-bit (r 10) 1603200) := by
    simp [result,thresholds,li,lt,sub,rev,choose,select,evaluate,Op.write,Op.result,sext,z]
  rcases bin _ h with a|a <;> simp [e,a,Stream.invert]

end GlideRV
