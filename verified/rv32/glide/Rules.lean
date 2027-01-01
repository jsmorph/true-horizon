import rv32.glide.Equations
namespace GlideRV
set_option maxHeartbeats 2000000

@[simp] theorem yes (x y : W) : select 1 x y = x := by
  rw [select, UInt32.mul_one, UInt32.add_comm, UInt32.sub_add_cancel]
@[simp] theorem no (x y : W) : select 0 x y = y := by simp [select]

def ProjectRule (x : Regs) (y : W × W) : Prop :=
  ∀ n e c s : Int, x 10 = .ofInt n → x 11 = .ofInt e → x 12 = .ofInt c → x 13 = .ofInt s →
    y = (UInt32.ofInt (n*c+e*s), UInt32.ofInt (e*c-n*s)) ∧
    (n.natAbs ≤ 5000 → e.natAbs ≤ 5000 → c.natAbs ≤ 10000 → s.natAbs ≤ 10000 →
      y.1.toInt32.toInt = n*c+e*s ∧ y.2.toInt32.toInt = e*c-n*s ∧
      (n*c+e*s).natAbs ≤ 100000000 ∧ (e*c-n*s).natAbs ≤ 100000000)

private theorem signed (v : Int) (h : v.natAbs ≤ 100000000) :
    (UInt32.ofInt v).toInt32.toInt = v := by
  have e : (UInt32.ofInt v).toInt32 = Int32.ofInt v := by
    apply Int32.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    change (UInt32.ofNat (v % 2 ^ 32).toNat).toNat = (BitVec.ofInt 32 v).toNat
    simp [UInt32.toNat_ofNat', BitVec.toNat_ofInt]
    omega
  rw [e]
  exact Int32.toInt_ofInt_of_le (by omega) (by omega)

theorem project_correct (x : Regs) (_ : x 0 = 0) : ProjectRule x (result project x) := by
  intro n e c s hn he hc hs
  rw [project_eq,hn,he,hc,hs]
  have eq : (UInt32.ofInt n * UInt32.ofInt c + UInt32.ofInt e * UInt32.ofInt s,
      UInt32.ofInt e * UInt32.ofInt c - UInt32.ofInt n * UInt32.ofInt s) =
      (UInt32.ofInt (n*c+e*s), UInt32.ofInt (e*c-n*s)) := by
    simp only [Int.sub_eq_add_neg, UInt32.ofInt_add, UInt32.ofInt_mul, UInt32.ofInt_neg,
      UInt32.sub_eq_add_neg]
  refine ⟨eq, ?_⟩
  intro bn be bc bs
  have a : (n*c+e*s).natAbs ≤ 100000000 := by
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul bn bc) (Nat.mul_le_mul be bs)
  have b : (e*c-n*s).natAbs ≤ 100000000 := by
    apply Nat.le_trans (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul be bc) (Nat.mul_le_mul bn bs)
  rw [eq]
  exact ⟨signed _ a,signed _ b,a,b⟩

def LimitRule (x : Regs) (y : W × W) : Prop :=
  y = if (x 12).toNat < (x 10).toNat then (x 12, x 13) else (x 10, x 11)

theorem limit_correct (x : Regs) (_ : x 0 = 0) : LimitRule x (result limit x) := by
  simp only [limit_eq,LimitRule,bit,UInt32.lt_iff_toNat_lt]
  split <;> simp

def AdvanceRule (x : Regs) (y : W × W) : Prop :=
  y.1.toNat = (if x 10 = 2 then max (x 12).toNat (x 11).toNat else (x 12).toNat) ∧
  y.2 = if x 10 = 1 ∨ x 10 = 2 then 1 else 0

theorem step_spec (tag d prev : W) :
    (stepWords tag d prev).1.toNat = (if tag = 2 then max prev.toNat d.toNat else prev.toNat) ∧
    (stepWords tag d prev).2 = if tag = 1 ∨ tag = 2 then 1 else 0 := by
  by_cases a : tag = 2
  · subst tag
    by_cases h : prev < d <;> simp [stepWords,bit,h] <;> simp only [UInt32.lt_iff_toNat_lt] at h <;> omega
  by_cases b : tag = 1
  · subst tag; simp [stepWords,bit]
  by_cases c : tag = 0
  · subst tag; simp [stepWords,bit]
  simp only [← UInt32.toNat_inj, UInt32.reduceToNat] at a b c
  have h : ¬tag < 3 := by rw [UInt32.lt_iff_toNat_lt]; simp only [UInt32.reduceToNat]; omega
  have i : ¬tag < 2 := by rw [UInt32.lt_iff_toNat_lt]; simp only [UInt32.reduceToNat]; omega
  simp [stepWords,bit, ← UInt32.toNat_inj,UInt32.reduceToNat,h,i,a,b]

theorem advance_correct (x : Regs) (z : x 0 = 0) : AdvanceRule x (result advance x) := by
  rw [advance_eq _ z]; exact step_spec _ _ _

-- A blocked or unknown sample terminates the walk before the suffix.
def walk : List (W × W) → W → W
  | [], prev => prev
  | (tag,d)::xs, prev =>
    let z := stepWords tag d prev
    if z.2 = 1 then walk xs z.1 else z.1

def safeReach (xs : List (W × W)) : Nat :=
  (((xs.takeWhile (fun p => p.1 == 1 || p.1 == 2)).filter (fun p => p.1 == 2)).map
    (fun p => p.2.toNat)).foldr max 0

theorem walk_spec (xs : List (W × W)) (p : W) :
    (walk xs p).toNat = max p.toNat (safeReach xs) := by
  induction xs generalizing p with
  | nil => simp [walk,safeReach]
  | cons pair xs ih =>
    obtain ⟨t,d⟩ := pair
    obtain ⟨a,b⟩ := step_spec t d p
    rw [walk,b]
    by_cases h : t = 2
    · simp [h, safeReach,ih, (show (stepWords 2 d p).1.toNat = max p.toNat d.toNat by simpa [h] using a),
        Nat.max_assoc]
    by_cases g : t = 1
    · simp [g,safeReach,ih, (show (stepWords 1 d p).1.toNat = p.toNat by simpa [g] using a)]
    simp [h,g,safeReach,a]

def SmoothRule (x : Regs) (y : W × W) : Prop :=
  let a := (x 10).toNat
  let b := (x 11).toNat
  let c := (x 12).toNat
  a ≤ 80000 → b ≤ 80000 → c ≤ 80000 → y.1.toNat = min b ((a+2*b+c)/4)

theorem smooth_correct (x : Regs) (z : x 0 = 0) : SmoothRule x (result smooth x) := by
  simp only [SmoothRule,smooth_eq x z,bit,UInt32.lt_iff_toNat_lt]
  intro h i j
  split <;> simp only [yes,no,UInt32.toNat_add,UInt32.toNat_div,UInt32.reduceToNat] at * <;> omega

def EligibleRule (x : Regs) (y : W × W) : Prop :=
  (x 12).toNat ≤ 2400000000 → (x 13).toNat ≤ 1 →
  y.1 = if (x 11).toNat ≥ 2000000000 ∧ (x 11).toNat ≥ (x 12).toNat + 1000000 ∧ (x 12).toNat < 2200000001 ∧ x 13 = 1
        then x 10 else 65535

theorem eligible_correct (x : Regs) (z : x 0 = 0) : EligibleRule x (result eligible x) := by
  intro h i
  have h' : (x 12 + 1000000).toNat = (x 12).toNat + 1000000 := by
    rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega
  have hh : x 13 = 0 ∨ x 13 = 1 := by simp only [← UInt32.toNat_inj, UInt32.reduceToNat]; omega
  rw [eligible_eq x z]
  simp only [bit, UInt32.lt_iff_toNat_lt, h', UInt32.reduceToNat]
  rcases hh with j|j <;> rw [j] <;> by_cases a : (x 11).toNat < 2000000000 <;>
    by_cases b : (x 11).toNat < (x 12).toNat + 1000000 <;>
    by_cases c : (x 12).toNat < 2200000001 <;> simp [a,b,c,show ((x 11).toNat ≥ 2000000000) ↔ ¬ (x 11).toNat < 2000000000 by omega,
      show ((x 11).toNat ≥ (x 12).toNat + 1000000) ↔ ¬ (x 11).toNat < (x 12).toNat + 1000000 by omega]

def StartRule (x : Regs) (y : W × W) : Prop :=
  let a := (x 10).toNat
  let loss := ((x 11).toNat+(x 12).toNat)*100
  a ≤ 20000000 → loss ≤ 20000000 →
    if loss ≤ a then y.1.toNat = a-loss else 20000000 < y.1.toNat

theorem start_correct (x : Regs) (z : x 0 = 0) : StartRule x (result start x) := by
  simp only [StartRule,start_eq _ z,UInt32.toNat_sub,UInt32.toNat_mul,UInt32.toNat_add,
    UInt32.reduceToNat]
  intro a b
  split <;> omega
end GlideRV
