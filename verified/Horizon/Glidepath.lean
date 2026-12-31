module
public import Std
@[expose] public section
namespace Horizon

-- Path height in milli-feet, angular loss fraction in ppm.
-- Keep sub-milli-foot margins through the comparison.
def dotMargin (height fraction raised : UInt64) : UInt64 :=
  let limit := if raised = 1 then 50000000000 else 40000000000
  if height*fraction < limit then limit else height*fraction

theorem dot_margin_spec (h f r : UInt64) (hh : h.toNat ≤ 200000000) (hf : f.toNat ≤ 1000000) :
    (dotMargin h f r).toNat = max (h.toNat*f.toNat)
      (if r = 1 then 50000000000 else 40000000000) := by
  have bd := Nat.mul_le_mul hh hf
  have eq : (h*f).toNat = h.toNat*f.toNat := by rw [UInt64.toNat_mul]; omega
  by_cases mode : r = 1 <;>
    simp only [dotMargin,mode,ite_false,ite_true,apply_ite UInt64.toNat,
      UInt64.lt_iff_toNat_lt,UInt64.reduceToNat,eq] <;> split <;> omega

-- Distance to the threshold uses the pathProfile bias. A change
-- strictly greater than half a nautical mile begins a new history.
def pathJump (prev now : UInt64) : UInt64 :=
  if prev+500000 < now || now+500000 < prev then 1 else 0

theorem path_jump_spec (p n : UInt64) (hp : p.toNat ≤ 2800000000) (hn : n.toNat ≤ 2800000000) :
    pathJump p n = 1 ↔ 500000 < max p.toNat n.toNat - min p.toNat n.toNat := by
  simp [pathJump,UInt64.lt_iff_toNat_lt,UInt64.toNat_add]
  omega

-- 0 idle, 1+elapsed ms while pending, 2001 active. Capture persists
-- through a temporary excursion outside the vertical window.
def watchAge (age dt armed low trip clear : UInt64) : UInt64 :=
  if age = 2001 then (if low < clear then 0 else 2001)
  else if armed ≠ 1 || low ≤ trip then 0
  else if age = 0 then 1
  else if age+dt ≥ 2001 then 2001 else age+dt

def AgeRule (old dt armed low trip clear out : UInt64) : Prop :=
  let armedNow := armed = 1 ∧ trip < low
  let pending := old ≠ 2001 ∧ armedNow
  let raised := (old = 2001 ∧ clear ≤ low) ∨
    (pending ∧ old ≠ 0 ∧ 2001 ≤ old.toNat+dt.toNat)
  (out = 2001 ↔ raised) ∧
  (out ≠ 0 ↔ pending ∨ raised) ∧
  (out ≠ 0 → out ≠ 2001 → out.toNat = if old = 0 then 1 else old.toNat+dt.toNat) ∧
  out.toNat ≤ 2001

theorem watch_age_spec (a d k x u v : UInt64) (ha : a.toNat ≤ 2001)
    (hd : d.toNat < 4294967296) : AgeRule a d k x u v (watchAge a d k x u v) := by
  have sum : (a+d).toNat = a.toNat+d.toNat := by rw [UInt64.toNat_add]; omega
  simp only [watchAge,AgeRule,Bool.or_eq_true,decide_eq_true_eq,ge_iff_le,
    UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,← UInt64.toNat_inj,sum,UInt64.reduceToNat]
  grind

def pathWatch (age captured dt valid jump height shortfall trip clear away : UInt64) :
    UInt64 × UInt64 :=
  let old := if jump = 1 then 0 else age
  let seen := if jump = 1 then 0 else captured
  let low := shortfall*1000000
  let armed := if seen = 1 || away = 1 then 1 else 0
  if valid ≠ 1 then (0,0)
  else if height < 150000 || height > 1000000 then (0,seen)
  else (watchAge old dt armed low trip clear,if low < clear then 1 else seen)

def WatchModel (age cap dt valid jump height shortage trip clear away : UInt64)
    (y : UInt64 × UInt64) : Prop :=
  let prev := if jump = 1 then 0 else age
  let seen := if jump = 1 then 0 else cap
  let armed : UInt64 := if seen = 1 || away = 1 then 1 else 0
  let inBand := 150000 ≤ height.toNat ∧ height.toNat ≤ 1000000
  (valid ≠ 1 → y = (0,0)) ∧
  (valid = 1 → ¬inBand → y = (0,seen)) ∧
  (valid = 1 → inBand →
    AgeRule prev dt armed (shortage*1000000) trip clear y.1 ∧
    y.2 = (if shortage.toNat*1000000 < clear.toNat then 1 else seen))

theorem path_watch_spec (a c d ok j h x hi lo away : UInt64) (ha : a.toNat ≤ 2001)
    (hd : d.toNat < 4294967296) (hx : x.toNat ≤ 200000000) :
    WatchModel a c d ok j h x hi lo away (pathWatch a c d ok j h x hi lo away) := by
  have old : (if j = 1 then (0 : UInt64) else a).toNat ≤ 2001 := by split <;> simp [ha]
  have low : (x*1000000).toNat = x.toNat*1000000 := by simp [UInt64.toNat_mul]; omega
  by_cases good : ok = 1
  · by_cases band : 150000 ≤ h.toNat ∧ h.toNat ≤ 1000000
    · have no : ¬(h < 150000 ∨ 1000000 < h) := by simp [UInt64.lt_iff_toNat_lt]; omega
      simp only [pathWatch,WatchModel,good,band,gt_iff_lt,Bool.or_eq_true,decide_eq_true_eq,no,
        ne_eq,not_true_eq_false,ite_false,false_implies,true_and,implies_true,true_implies]
      refine ⟨watch_age_spec _ _ _ _ _ _ old hd,?_⟩
      simp only [UInt64.lt_iff_toNat_lt,low]
    · have out : h < 150000 ∨ 1000000 < h := by simp [UInt64.lt_iff_toNat_lt]; omega
      simp [WatchModel,pathWatch,good,band,gt_iff_lt,out]
  · simp [pathWatch,WatchModel,good]

end Horizon
