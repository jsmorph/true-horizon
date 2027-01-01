import rv32.glide.Rules
namespace GlideRV
set_option maxHeartbeats 3000000

def WindRule (x : Regs) (y : W × W) : Prop :=
  let v := (x 10).toNat
  let c := (x 11).toNat
  let f := (x 12).toNat
  let h := (x 13).toNat
  let t := (x 14).toNat
  let r := (x 15).toNat
  v ≤ 3000 → c ≤ 10000 → f ≤ 10000 → h ≤ 10000 → t ≤ 10000 → 400 ≤ r → r ≤ 6000 →
    let g := f+t-h
    let den := r*g
    if c < v ∧ f*f+c*c ≤ v*v ∧ v*v < (f+1)*(f+1)+c*c ∧ h < f+t ∧ v < 50*g then
      y.1.toNat = (607612*v+den-1)/den ∧ y.2.toNat = g
    else y = (0,0)

private theorem gate_value (v c f h t : W) :
    gate v c f h t =
    if c < v ∧ ¬v*v < f*f+c*c ∧ v*v < (f+1)*(f+1)+c*c ∧ h < f+t ∧ v < 50*(f+t-h)
    then 1 else 0 := by
  unfold gate bit
  by_cases a : c < v
  · by_cases b : v*v < f*f+c*c
    · simp [a,b]
    by_cases i : v*v < (f+1)*(f+1)+c*c
    · by_cases j : h < f+t
      · simp [a,b,i,j]
      · simp [a,b,i,j]
    · simp [a,b,i]
  · simp [a]

theorem wind_correct (x : Regs) (z : x 0 = 0) : WindRule x (result wind x) := by
  rw [wind_eq x z]
  simp only [WindRule]
  generalize x 10 = v, x 11 = c, x 12 = f, x 13 = h, x 14 = t, x 15 = r
  intro hv hc hf hh ht hr hr'
  have vv := Nat.mul_le_mul hv hv
  have cc := Nat.mul_le_mul hc hc
  have ff := Nat.mul_le_mul hf hf
  have ff' := Nat.mul_le_mul (show f.toNat+1 ≤ 10001 by omega) (show f.toNat+1 ≤ 10001 by omega)
  have upper : ((f+1)*(f+1)+c*c).toNat = (f.toNat+1)*(f.toNat+1)+c.toNat*c.toNat := by
    have fg : (f+1).toNat = f.toNat+1 := by
      simp only [UInt32.toNat_add, UInt32.reduceToNat]; omega
    simp only [UInt32.toNat_add, UInt32.toNat_mul,fg]; omega
  have lower : (f*f+c*c).toNat = f.toNat*f.toNat+c.toNat*c.toNat := by
    simp only [UInt32.toNat_add,UInt32.toNat_mul]; omega
  have air : (v*v).toNat = v.toNat*v.toNat := by rw [UInt32.toNat_mul]; omega
  have push : (f+t).toNat = f.toNat+t.toNat := by rw [UInt32.toNat_add]; omega
  have g : h.toNat < f.toNat+t.toNat → (f+t-h).toNat = f.toNat+t.toNat-h.toNat := by
    intro ok
    rw [UInt32.toNat_sub_of_le, push]
    rw [UInt32.le_iff_toNat_le,push]; omega
  simp only [windWords,gate_value,UInt32.lt_iff_toNat_lt,upper,lower,air,push,Nat.not_lt]
  by_cases valid : h.toNat < f.toNat+t.toNat
  · have gv := g valid
    have progress : (50*(f+t-h)).toNat = 50*(f.toNat+t.toNat-h.toNat) := by
      simp only [UInt32.toNat_mul,UInt32.reduceToNat,gv]; omega
    rw [progress]
    split
    · have denBound := Nat.mul_le_mul hr' (show f.toNat+t.toNat-h.toNat ≤ 20000 by omega)
      have pos := Nat.mul_le_mul hr (show 1 ≤ f.toNat+t.toNat-h.toNat by omega)
      have den : (r*(f+t-h)).toNat = r.toNat*(f.toNat+t.toNat-h.toNat) := by
        rw [UInt32.toNat_mul,gv]; omega
      have nz : r*(f+t-h) ≠ 0 := by
        intro bad; rw [bad] at den; simp only [UInt32.reduceToNat] at den; omega
      simp only [UInt32.mul_one,quotient,nz,↓reduceIte,UInt32.toNat_div,den,gv,and_true]
      congr 1
      rw [UInt32.toNat_sub, UInt32.toNat_add,den,UInt32.toNat_mul]
      simp only [UInt32.reduceToNat]; omega
    · simp
  · simp [valid]
end GlideRV
