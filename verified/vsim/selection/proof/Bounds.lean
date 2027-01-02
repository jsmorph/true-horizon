import vsim.selection.proof.Spec
open P4 GlideRV
namespace VSIM.Selection
set_option maxHeartbeats 3000000

def Valid (a : Bounds) (top width : Nat) :=
  a.lo.toNat ≤ a.hi.toNat ∧ a.hi.toNat ≤ top ∧ a.hi.toNat - a.lo.toNat ≤ width

theorem within_iff (a : Bounds) (top width : W) :
    within a top width = true ↔ Valid a top.toNat width.toNat := by
  have := UInt32.toNat_lt a.hi
  simp [within,Valid,UInt32.lt_iff_toNat_lt,UInt32.toNat_sub]
  omega

def Inside (a : Bounds) (n : Nat) := a.lo.toNat ≤ n ∧ n ≤ a.hi.toNat
def Close (u v d : Nat) := u ≤ v+d ∧ v ≤ u+d
def AllClose (a b : Bounds) (d : Nat) :=
  ∀ u v, Inside a u → Inside b v → Close u v d
def NoneClose (a b : Bounds) (d : Nat) :=
  ∀ u v, Inside a u → Inside b v → ¬Close u v d

-- An existential witness in the overlap case is the larger lower endpoint.
theorem residual {a b t w} {d : W} (ha : Valid a t w) (hb : Valid b t w)
    (top : t ≤ 36000) (tol : d.toNat ≤ 800) :
    (exceeds a b d = false ↔ AllClose a b d.toNat) ∧
    (separated a b d = true ↔ NoneClose a b d.toNat) := by
  unfold Valid at ha hb
  simp only [exceeds,separated,Bool.or_eq_true,Bool.or_eq_false_iff,decide_eq_true_eq,
    decide_eq_false_iff_not,UInt32.lt_iff_toNat_lt,UInt32.toNat_add]
  unfold NoneClose AllClose Inside Close
  refine ⟨⟨fun h u v hu hv => ?_,fun h => ?_⟩,⟨fun h u v hu hv => ?_,fun h => ?_⟩⟩
  · omega
  · have := h a.lo.toNat b.hi.toNat (by omega) (by omega)
    have := h a.hi.toNat b.lo.toNat (by omega) (by omega)
    omega
  · omega
  · have := h a.hi.toNat b.lo.toNat (by omega) (by omega)
    have := h a.lo.toNat b.hi.toNat (by omega) (by omega)
    by_cases h1 : a.lo.toNat ≤ b.lo.toNat
    · by_cases h2 : b.lo.toNat ≤ a.hi.toNat
      · exact False.elim (h _ _ ⟨h1,h2⟩ ⟨Nat.le_refl _,hb.1⟩ (by omega))
      · omega
    · by_cases h2 : a.lo.toNat ≤ b.hi.toNat
      · exact False.elim (h _ _ ⟨Nat.le_refl _,ha.1⟩ ⟨by omega,h2⟩ (by omega))
      · omega

theorem limits {x i} (h : usable x i = true) :
    Valid (bank x i) 36000 400 ∧ Valid (pitch x i) 18000 200 := by
  simp only [usable,narrow,Bool.and_eq_true,within_iff] at h
  exact h.2

theorem comparison {x} (h : dual x = true) :
    (agrees x = true ↔ basis x = 1 ∧ AllClose (bank x 0) (bank x 1) 800 ∧
      AllClose (pitch x 0) (pitch x 1) 400) ∧
    (far x = true ↔ basis x = 1 ∧ (NoneClose (bank x 0) (bank x 1) 800 ∨
      NoneClose (pitch x 0) (pitch x 1) 400)) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨ba,pa⟩ := limits a
  obtain ⟨bb,pb⟩ := limits b
  obtain ⟨c,e⟩ := residual (d:=800) ba bb (by decide) (by decide)
  obtain ⟨f,g⟩ := residual (d:=400) pa pb (by decide) (by decide)
  simp only [agrees,far,h,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,
    beq_iff_eq,c,e,f,g,UInt32.reduceToNat,true_and]

theorem exclusive {x} (ok : agrees x = true) : far x = false := by
  have h : dual x = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).1
  obtain ⟨_,bankOk,pitchOk⟩ := (comparison h).1.mp ok
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
  rw [← Bool.not_eq_true,(comparison h).2]
  rintro ⟨_,bad|bad⟩
  · exact bad _ _ ⟨Nat.le_refl _,(limits a).1.1⟩ ⟨Nat.le_refl _,(limits b).1.1⟩
      (bankOk _ _ ⟨Nat.le_refl _,(limits a).1.1⟩ ⟨Nat.le_refl _,(limits b).1.1⟩)
  · exact bad _ _ ⟨Nat.le_refl _,(limits a).2.1⟩ ⟨Nat.le_refl _,(limits b).2.1⟩
      (pitchOk _ _ ⟨Nat.le_refl _,(limits a).2.1⟩ ⟨Nat.le_refl _,(limits b).2.1⟩)
end VSIM.Selection
