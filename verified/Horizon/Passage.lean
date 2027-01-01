module
public import Std
@[expose] public section
namespace Horizon

-- Output codes 0 stay, 1 completed, 2 recover direct to fix, 3 past MAP.
-- Compare the projection in its original signed trackLine units. Even
-- one positive unit before a fly-over must not count as past the fix.
def linePass (along range lead map : UInt64) : UInt64 :=
  if map = 1 && along ≤ 400000000000000 then 3
  else if range ≥ 2500000 && along < 400500000000000 then 2
  else if map ≠ 1 && range < 2500000 && along ≤ 400000000000000+lead*1000000 then 1
  else 0

def LinePassModel (x d l m z : UInt64) : Prop :=
  let past := m = 1 ∧ x.toNat ≤ 400000000000000
  (z = 3 ↔ past) ∧
  (z = 2 ↔ ¬past ∧ 2500000 ≤ d.toNat ∧ x.toNat < 400500000000000) ∧
  (z = 1 ↔ m ≠ 1 ∧ d.toNat < 2500000 ∧ (x.toNat : Int)-400000000000000 ≤ l.toNat*1000000) ∧
  (z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3)

theorem line_pass_spec (x d l m : UInt64) (hl : l.toNat ≤ 11000000) :
    LinePassModel x d l m (linePass x d l m) := by
  have eq : (400000000000000+l*1000000).toNat = 400000000000000+l.toNat*1000000 := by
    simp only [UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat]; omega
  simp only [LinePassModel,linePass,Bool.and_eq_true,decide_eq_true_eq,ge_iff_le,
    UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,eq,UInt64.reduceToNat]
  grind

-- Signed angle determines passage. A positive angle whose rounded arc
-- length is zero must not bypass a fly-over or a missed approach point.
def arcPass (left distance lead map : UInt64) : UInt64 :=
  if left ≤ 360000 then (if map = 1 then 3 else 1)
  else if map ≠ 1 && lead ≠ 0 && distance ≤ lead then 1 else 0

def ArcPassModel (x d l m z : UInt64) : Prop :=
  (z = 3 ↔ m = 1 ∧ x.toNat ≤ 360000) ∧
  (z = 1 ↔ m ≠ 1 ∧ (x.toNat ≤ 360000 ∨ (0 < l.toNat ∧ d.toNat ≤ l.toNat))) ∧
  (z = 0 ∨ z = 1 ∨ z = 3)

theorem arc_pass_spec (x d l m : UInt64) : ArcPassModel x d l m (arcPass x d l m) := by
  have pos : l ≠ 0 ↔ 0 < l.toNat := by simp [← UInt64.toNat_inj]; omega
  simp only [ArcPassModel,arcPass,pos,Bool.and_eq_true,decide_eq_true_eq,
    UInt64.le_iff_toNat_le,UInt64.reduceToNat]
  grind

-- Lead is measured along the incoming course. Convert it to a
-- perpendicular threshold in trackLine units before comparing.
def interceptPass (next line gap cross lead sine : UInt64) : UInt64 :=
  let limit := if lead*sine < 200000000000 then 200000000000 else lead*sine
  if next = 1 && (line ≠ 1 || gap < 15000 ||
      (400000000000000 ≤ cross+limit && cross ≤ 400000000000000+limit)) then 1 else 0

def InterceptModel (n g a x l s : UInt64) : Prop :=
  let radius := max 200000000000 (l.toNat*s.toNat)
  n = 1 ∧ (g ≠ 1 ∨ a.toNat < 15000 ∨
    max x.toNat 400000000000000 - min x.toNat 400000000000000 ≤ radius)

theorem intercept_pass_spec (n g a x l s : UInt64) (hx : x.toNat ≤ 800000000000000)
    (hl : l.toNat ≤ 11000000) (hs : s.toNat ≤ 1000000) :
    interceptPass n g a x l s = 1 ↔ InterceptModel n g a x l s := by
  let d := if l*s < 200000000000 then (200000000000 : UInt64) else l*s
  have prod := Nat.mul_le_mul hl hs
  have mul : (l*s).toNat = l.toNat*s.toNat := by
    rw [UInt64.toNat_mul,Nat.mod_eq_of_lt (by omega)]
  have ed : d.toNat = max 200000000000 (l.toNat*s.toNat) := by
    simp only [d,UInt64.lt_iff_toNat_lt,mul,UInt64.reduceToNat,apply_ite UInt64.toNat]
    split <;> omega
  have add : (x+d).toNat = x.toNat+d.toNat := by rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  have add' : (400000000000000+d).toNat = 400000000000000+d.toNat := by
    simp only [UInt64.toNat_add,UInt64.reduceToNat]; omega
  change (if n = 1 && (g ≠ 1 || a < 15000 ||
      (400000000000000 ≤ x+d && x ≤ 400000000000000+d)) then (1 : UInt64) else 0) = 1 ↔ _
  simp only [InterceptModel,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,add,add',UInt64.reduceToNat]
  grind

def altitudePass (alt target distance : UInt64) : UInt64 :=
  if target = 0 then (if distance > 2000000 then 1 else 0)
  else if alt ≠ 0 && alt+50 ≥ target then 1 else 0

theorem altitude_pass_spec (a t d : UInt64) (ha : a.toNat ≤ 200000) :
    altitudePass a t d = 1 ↔ (t = 0 ∧ 2000000 < d.toNat) ∨
      (t ≠ 0 ∧ a ≠ 0 ∧ t.toNat ≤ a.toNat+50) := by
  have e : (a+50).toNat = a.toNat+50 := by simp [UInt64.toNat_add]; omega
  simp [altitudePass,ge_iff_le,gt_iff_lt,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,e]; grind

-- Use holdOut for the outbound projection and trackLine for the inbound.
def holdGates (start outbound lead along range : UInt64) : UInt64 × UInt64 × UInt64 :=
  (if start < 300000 then 1 else 0,
   if outbound ≤ 800000000000000+lead*500000 then 1 else 0,
   if along ≤ 400000000000000 && range < 2000000 then 1 else 0)

def GatesModel (s o l a d : UInt64) (z : UInt64 × UInt64 × UInt64) : Prop :=
  (z.1 = 1 ↔ s.toNat < 300000) ∧
  (z.2.1 = 1 ↔ 2*o.toNat ≤ 1600000000000000+l.toNat*1000000) ∧
  (z.2.2 = 1 ↔ a.toNat ≤ 400000000000000 ∧ d.toNat < 2000000)

theorem gates_spec (s o l a d : UInt64) (hl : l.toNat ≤ 11000000) :
    GatesModel s o l a d (holdGates s o l a d) := by
  have e : (800000000000000+l*500000).toNat = 800000000000000+l.toNat*500000 := by
    simp only [UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat]; omega
  simp [GatesModel,holdGates,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,e]
  omega

end Horizon
