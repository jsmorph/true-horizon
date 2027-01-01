import rv32.glide.Rules
namespace GlideRV
set_option maxHeartbeats 3000000

def CostsRule (x : Regs) (y : W × W) : Prop :=
  let v := (x 10).toNat
  let w := (x 11).toNat
  let t := (x 12).toNat
  let r := (x 13).toNat
  v ≤ 300 → w ≤ v → t ≤ 180 → 400 ≤ r → r ≤ 6000 →
    y.1.toNat = (3569*t*v*v+10000*r-1)/(10000*r) ∧
    y.2.toNat = ((v*v-w*w)*44271 + 999999)/1000000 ∧
    y.1.toNat + y.2.toNat ≤ 200000

-- The quotient/remainder split preserves the single upward rounding.
private theorem exact_division (p v r : Nat) (hr : 400 ≤ r) :
    (p/10000*v + (p%10000*v+9999)/10000 + r - 1)/r =
    (p*v + 10000*r-1)/(10000*r) := by
  have eq : p*v = p%10000*v + 10000*(p/10000*v) := by
    rw [← Nat.mul_assoc,← Nat.add_mul, Nat.mod_add_div]
  rw [← Nat.div_div_eq_div_mul]
  congr 1
  omega

theorem costs_correct (x : Regs) (_ : x 0 = 0) : CostsRule x (result costs x) := by
  simp only [CostsRule,costs_eq,costWords]
  generalize x 10 = v, x 11 = w, x 12 = t, x 13 = r
  intro hv hw ht hr hr'
  have nz : r ≠ 0 := by intro hz; rw [hz] at hr; contradiction
  have pBound := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 3569) ht) hv
  have p : (3569*t*v).toNat = 3569*t.toNat*v.toNat := by
    rw [UInt32.toNat_mul,UInt32.toNat_mul]; simp only [UInt32.reduceToNat]
    rw [Nat.mod_eq_of_lt (show 3569*t.toNat < 2^32 by omega)]; omega
  let m := 3569*t.toNat*v.toNat
  have qBound := Nat.mul_le_mul (show m/10000 ≤ 19273 by unfold m; omega) hv
  have rBound := Nat.mul_le_mul (show m%10000 ≤ 9999 by omega) hv
  have q : (3569*t*v/10000*v).toNat = m/10000*v.toNat := by
    rw [UInt32.toNat_mul,UInt32.toNat_div,p]; simp only [UInt32.reduceToNat]; unfold m at *; omega
  have rem : ((3569*t*v%10000*v+10000+4294967295)/10000).toNat =
      (m%10000*v.toNat+9999)/10000 := by
    simp only [UInt32.toNat_div,UInt32.toNat_add,UInt32.toNat_mul (3569*t*v%10000),
      UInt32.toNat_mod,p,UInt32.reduceToNat]; unfold m at *; omega
  have numer : (3569*t*v/10000*v + (3569*t*v%10000*v+10000+4294967295)/10000 +
      r+4294967295).toNat = m/10000*v.toNat + (m%10000*v.toNat+9999)/10000 + r.toNat-1 := by
    simp only [UInt32.toNat_add,q,rem,UInt32.reduceToNat]; omega
  have vv := Nat.mul_le_mul hv hv
  have ww := Nat.mul_le_mul hw hw
  have diff : (v*v-w*w).toNat = v.toNat*v.toNat-w.toNat*w.toNat := by
    simp only [UInt32.toNat_sub,UInt32.toNat_mul]; omega
  have speed : ((v*v-w*w)*44271+1000000+4294967295).toNat =
      (v.toNat*v.toNat-w.toNat*w.toNat)*44271+999999 := by
    simp only [UInt32.toNat_add,UInt32.toNat_mul,diff,UInt32.reduceToNat]; omega
  simp only [quotient,nz,↓reduceIte,UInt32.toNat_div,numer,speed,UInt32.reduceToNat]
  refine ⟨exact_division m v.toNat r.toNat hr,True.intro,?_⟩
  have small : (m/10000*v.toNat+(m%10000*v.toNat+9999)/10000+r.toNat-1)/r.toNat < 20000 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < r.toNat)).mpr
    omega
  omega
end GlideRV
