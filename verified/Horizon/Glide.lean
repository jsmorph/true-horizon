module
public import Std
@[expose] public section
namespace Horizon

-- Margins in sixteenths of a foot biased by 65536 ft. Host rounds down.
-- Ranking ties go to the first field in the sweep.
def adjusted (id raw incumbent : UInt64) : UInt64 :=
  if id = incumbent then raw + 4000 else raw

def band (score : UInt64) : UInt64 :=
  if score < 1056576 then 0 else if score < 1064576 then 1
  else if score < 1072576 then 2 else 3

def rankAbove (a surface length b otherSurface otherLength : UInt64) : UInt64 :=
  if band a > band b then 1 else if band a < band b then 0
  else if surface > otherSurface then 1 else if surface < otherSurface then 0
  else if length > otherLength then 1 else if length < otherLength then 0
  else if a > b then 1 else 0

/-- 1 means replace the running best by the incoming row. Identifier 0 is absent. -/
def offer (id raw surface length best spare surf len incumbent excluded : UInt64) : UInt64 :=
  if id = 0 then 0 else if id = excluded then 0 else if best = 0 then 1
  else if raw < 1048576 then
    if spare < 1048576 then
      if adjusted id raw incumbent > adjusted best spare incumbent then 1 else 0
    else 0
  else if spare < 1048576 then 1
  else rankAbove (adjusted id raw incumbent) surface length
                 (adjusted best spare incumbent) surf len

/-- The host resolves the incumbent against this sweep, using 0 if missing or excluded.
    The three outputs are the selected ID, challenger ID and challenger start time. -/
def settle (best spare mine raw rival since now : UInt64) : UInt64 × UInt64 × UInt64 :=
  if best = 0 then (0, 0, 0)
  else if mine = 0 then (best, 0, 0)
  else if mine = best then (best, 0, 0)
  else if raw < 1048576 && spare >= 1048576 then (best, 0, 0)
  else if rival = best && since <= now then
    if now - since >= 3000 then (best, 0, 0) else (mine, best, since)
  else (mine, best, now)

structure Field where
  id : UInt64
  raw : UInt64
  surface : UInt64
  length : UInt64

def Field.admitted (x : Field) (excluded : UInt64) : Prop :=
  x.id ≠ 0 ∧ x.id ≠ excluded

def Field.reaches (x : Field) : Prop := 1048576 ≤ x.raw.toNat

def takeRow (inc excluded : UInt64) (old x : Field) : Field :=
  if offer x.id x.raw x.surface x.length old.id old.raw old.surface old.length inc excluded = 1
  then x else old

def emptyField : Field := ⟨0,0,0,0⟩

def sweep (inc excluded : UInt64) (rows : List Field) :=
  rows.foldl (takeRow inc excluded) emptyField

/-- This statement refers only to the rows supplied, irrespective of size or order.
    A chosen ID belongs to the input, respects the exclusion, and cannot be short
    if any eligible field has nonnegative raw height. -/
def Choice (rows : List Field) (excluded : UInt64) (out : Field) : Prop :=
  (out.id = 0 ∧ ∀ x ∈ rows, ¬ x.admitted excluded) ∨
  (out ∈ rows ∧ out.admitted excluded ∧
    ∀ x ∈ rows, x.admitted excluded → x.reaches → out.reaches)

theorem offer_laws (i r s l b t u v k o : UInt64) :
    let w := offer i r s l b t u v k o
    (w = 0 ∨ w = 1) ∧
    (i = 0 ∨ i = o → w = 0) ∧
    (i ≠ 0 → i ≠ o → b = 0 → w = 1) ∧
    (i ≠ 0 → i ≠ o → t < 1048576 → ¬ r < 1048576 → w = 1) ∧
    (b ≠ 0 → ¬ t < 1048576 → r < 1048576 → w = 0) := by
  simp only [offer]
  have rank (x y : UInt64) : rankAbove x s l y u v = 0 ∨ rankAbove x s l y u v = 1 := by
    unfold rankAbove
    repeat' split
    all_goals simp
  specialize rank (adjusted i r k) (adjusted b t k)
  grind

theorem sweep_correct (inc excluded : UInt64) (xs : List Field) :
    Choice xs excluded (sweep inc excluded xs) := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => simp [Choice, sweep, emptyField]
  | cons x tail ih =>
    rw [List.reverse_cons]
    let rows := tail.reverse
    let b := sweep inc excluded rows
    change Choice rows excluded b at ih
    have laws := offer_laws x.id x.raw x.surface x.length b.id b.raw b.surface b.length inc excluded
    have eqn : sweep inc excluded (rows ++ [x]) = takeRow inc excluded b x := by
      simp [sweep, b, List.foldl_append]
    rw [eqn]
    simp only [Choice, Field.admitted, Field.reaches, List.mem_append, List.mem_singleton,
      show ∀ r : UInt64, 1048576 ≤ r.toNat ↔ ¬ r < 1048576 from fun r => by
        simp [UInt64.lt_iff_toNat_lt]] at ih ⊢
    unfold takeRow
    split <;> grind

theorem settle_immediate (b t i r v s n : UInt64)
    (hb : b ≠ 0) (good : t.toNat ≥ 1048576) (short : r.toNat < 1048576) :
    settle b t i r v s n = (b, 0, 0) := by
  simp [settle, hb, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, good, short]

theorem settle_wait (b t i r v s n : UInt64)
    (hb : b ≠ 0) (hi : i ≠ 0) (diff : i ≠ b)
    (noOverride : ¬ (r.toNat < 1048576 ∧ t.toNat ≥ 1048576)) :
    (settle b t i r v s n).1 = b ↔ v = b ∧ s.toNat + 3000 ≤ n.toNat := by
  by_cases ht : s ≤ n
  · have d := UInt64.toNat_sub_of_le n s ht
    simp [settle, hb, hi, diff, ht, UInt64.lt_iff_toNat_lt,
      UInt64.le_iff_toNat_le, noOverride, d, apply_ite Prod.fst]
    grind
  · have hn := mt UInt64.le_iff_toNat_le.mpr ht
    simp [settle, hb, hi, diff, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
      noOverride, hn, show ¬ s.toNat + 3000 ≤ n.toNat by omega]

/-- The incumbent is looked up again among the current eligible candidates.
    In particular its raw margin for this frame cannot come from an old sweep. -/
theorem selection_reaches (xs : List Field) (inc ex r s now : UInt64) (old : Field)
    (found : old.id = 0 ∨ (old ∈ xs ∧ old.admitted ex))
    (has : ∃ y ∈ xs, y.admitted ex ∧ y.reaches) :
    let b := sweep inc ex xs
    let id := (settle b.id b.raw old.id old.raw r s now).1
    ∃ z ∈ xs, z.admitted ex ∧ z.reaches ∧ z.id = id := by
  let b := sweep inc ex xs
  have h : Choice xs ex b := sweep_correct inc ex xs
  obtain ⟨y, hy, he, hr⟩ := has
  rcases h with none | ⟨hm, ha, hg⟩
  · exact False.elim (none.2 y hy he)
  have hb := hg y hy he hr
  show ∃ z ∈ xs, z.admitted ex ∧ z.reaches ∧
    z.id = (settle b.id b.raw old.id old.raw r s now).1
  by_cases short : old.raw.toNat < 1048576
  · rw [settle_immediate _ _ _ _ _ _ _ ha.1 hb short]
    exact ⟨b, hm, ha, hb, rfl⟩
  have alternatives : (settle b.id b.raw old.id old.raw r s now).1 = b.id ∨
      (old.id ≠ 0 ∧ (settle b.id b.raw old.id old.raw r s now).1 = old.id) := by
    unfold settle
    grind
  rcases alternatives with h | ⟨hn,h⟩
  · exact ⟨b, hm, ha, hb, h.symm⟩
  · have f := found.resolve_left hn
    exact ⟨old, f.1, f.2, Nat.le_of_not_gt short, h.symm⟩

-- Strict lexicographic order. Equality leaves the first field in place.
theorem ranking_spec (a s l b u v : UInt64) :
    rankAbove a s l b u v = 1 ↔
      (band b).toNat < (band a).toNat ∨
      (band a = band b ∧ (u < s ∨ (s = u ∧ (v < l ∨ (l = v ∧ b < a))))) := by
  simp only [rankAbove, gt_iff_lt, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj,
    apply_ite UInt64.toNat, UInt64.reduceToNat]
  repeat' split
  all_goals simp <;> omega

theorem bonus_spec (i r k : UInt64) (hr : r.toNat ≤ 2097152) :
    (adjusted i r k).toNat = r.toNat + if i = k then 250*16 else 0 := by
  simp [adjusted, apply_ite UInt64.toNat, UInt64.toNat_add]
  split <;> omega

theorem band_spec (a : UInt64) :
    (band a).toNat = min 3 ((a.toNat - 1048576) / 8000) := by
  simp [band, apply_ite UInt64.toNat, UInt64.lt_iff_toNat_lt]
  repeat' split
  all_goals omega

end Horizon
