import rv32.glide.Rules
namespace GlideRV
set_option maxHeartbeats 3000000

-- The returned difference is signed after removing the two-billion bias.
-- Keep the identity in natural numbers so negative margins cannot saturate.
def PointRule (x : Regs) (y : W × W) : Prop :=
  let a := (x 10).toNat
  let v := (x 11).toNat
  let d := (x 12).toNat
  let g := (x 13).toNat
  let r := (x 14).toNat
  let f := (x 15).toNat
  let k := (x 16).toNat
  a ≤ 20000000 → v ≤ 50000 → d ≤ 80000 → g ≤ 20000000 → r ≤ 5000 →
  d*v ≤ 750000000 → f ≤ 1 → k ≤ 1 →
    let need := min d 2000 * r
    let due := if f = 1 then need else min need 600000
    let lost := 2*(d*v)
    let used := 20*g+lost
    y.1.toNat + used + due = 2000000000 + 20*a ∧
    y.2 = if k ≠ 1 then 3 else if 20*a < lost+130272000 ∨ 20*a < used+due then 0
          else if 20*a < used+need then 1 else 2

private theorem classify (a u l n r k : W) (hk : k.toNat ≤ 1) :
    classification a u l n r k =
    if k.toNat ≠ 1 then 3 else if a < 130272000+l ∨ a < u+r then 0
    else if a < u+n then 1 else 2 := by
  have h : k = 0 ∨ k = 1 := by simp only [← UInt32.toNat_inj, UInt32.reduceToNat]; omega
  rcases h with b|b
  · simp [classification,b]
  by_cases i : a < 130272000+l
  · simp [classification,b,bit,i]
  by_cases j : a < u+r
  · simp [classification,b,bit,i,j]
  by_cases m : a < u+n <;> simp [classification,b,bit,i,j,m]

private theorem need_value (d r : W) (hr : r.toNat ≤ 5000) :
    (select (bit d 2000) d 2000 * r).toNat = min d.toNat 2000 * r.toNat := by
  have n : (select (bit d 2000) d 2000).toNat = min d.toNat 2000 := by
    simp only [bit, UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]
    split <;> simp only [yes,no,UInt32.reduceToNat] <;> omega
  rw [UInt32.toNat_mul,n]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.min_le_right _ _) hr) (by decide))

private theorem due_value (n f : W) (hf : f.toNat ≤ 1) :
    (select (bit 600000 n * (1-f)) 600000 n).toNat =
    if f.toNat = 1 then n.toNat else min n.toNat 600000 := by
  have h : f = 0 ∨ f = 1 := by simp only [← UInt32.toNat_inj, UInt32.reduceToNat]; omega
  rcases h with b|b
  · simp only [bit,UInt32.lt_iff_toNat_lt,b,UInt32.reduceToNat]
    split <;> simp <;> omega
  · simp [b]

theorem point_correct (x : Regs) (z : x 0 = 0) : PointRule x (result point x) := by
  simp only [PointRule,point_eq x z,pointWords]
  generalize x 10 = a, x 11 = v, x 12 = d, x 13 = g, x 14 = r, x 15 = f, x 16 = k
  intro ha _ _ hg hr hl hf hk
  let n := select (bit d 2000) d 2000 * r
  let due := select (bit 600000 n * (1-f)) 600000 n
  let used := g*20 + (d*v+d*v)
  have nv : n.toNat = min d.toNat 2000 * r.toNat := need_value d r hr
  have dv : due.toNat = if f.toNat = 1 then n.toNat else min n.toNat 600000 := due_value n f hf
  have nb : n.toNat ≤ 10000000 := by
    rw [nv]; exact Nat.mul_le_mul (Nat.min_le_right _ _) hr
  have db : due.toNat ≤ 10000000 := by rw [dv]; split <;> omega
  have uv : used.toNat = 20*g.toNat+2*(d.toNat*v.toNat) := by
    simp only [used,UInt32.toNat_add,UInt32.toNat_mul,UInt32.reduceToNat]; omega
  have av : (a*20).toNat = 20*a.toNat := by
    simp only [UInt32.toNat_mul,UInt32.reduceToNat]; omega
  have m : (used+due).toNat = used.toNat+due.toNat := by rw [UInt32.toNat_add]; omega
  have full : (used+n).toNat = used.toNat+n.toNat := by rw [UInt32.toNat_add]; omega
  have floor : (130272000+(d*v+d*v)).toNat = 2*(d.toNat*v.toNat)+130272000 := by
    simp only [UInt32.toNat_add,UInt32.toNat_mul,UInt32.reduceToNat]; omega
  constructor
  · change (2000000000 + a*20 - (used+due)).toNat + _ + _ = _
    rw [UInt32.toNat_sub,m,UInt32.toNat_add 2000000000,av,← uv,← nv,← dv]
    simp only [UInt32.reduceToNat]; omega
  · change classification (a*20) used (d*v+d*v) n due k = _
    rw [classify _ _ _ _ _ _ hk]
    simp only [UInt32.lt_iff_toNat_lt,av,floor,m,full,uv,dv,nv]
end GlideRV
