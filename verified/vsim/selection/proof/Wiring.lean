import vsim.selection.proof.Gate
import vsim.selection.proof.History

open P4 GlideRV
namespace VSIM.Selection
set_option maxHeartbeats 5000000

def bindings (v : Words) := [v 7,v 11,v 12,v 13,v 14,v 15]

theorem Program.bound {p : Program} {b start xs x} (r : p.init b start)
    (path : p.Runs start xs x) : bindings x = [b 25,b 26,b 27,b 28,b 29,b 30] := by
  induction path with
  | nil =>
    have f := field (initialized r)
    unfold bindings
    rw [f 7 (by decide),f 11 (by decide),f 12 (by decide),f 13 (by decide),
      f 14 (by decide),f 15 (by decide)]
    rfl
  | push _ c ih =>
    have f := field (refines c)
    unfold bindings
    rw [f 7 (by decide),f 11 (by decide),f 12 (by decide),f 13 (by decide),
      f 14 (by decide),f 15 (by decide)]
    exact ih

theorem Program.alias_lock {p : Program} {b start xs x y} (r : p.init b start)
    (path : p.Runs start xs x) (c : p.call x y)
    (bad : b 25 = 0 ∨ 0 ∈ [b 26,b 27,b 28,b 29,b 30] ∨
      ¬[b 26,b 27,b 28,b 29,b 30].Nodup) :
    y 6 = 1 ∧ chosenFields y = (0,0,0,0) := by
  apply sticky path _ c
  have f : start 6 = flag (invalid b) := field (initialized r) 6 (by decide)
  have e : invalid b = true := by
    simp [List.nodup_cons] at bad
    simp only [invalid,Bool.or_eq_true,beq_iff_eq]
    grind
  rw [f,e]
  rfl

def Release (x y : Words) (i : Nat) :=
  chosenFields y = fromLane x i ∧ lock x = false ∧ unresolved x = false ∧
  isolated x i = false ∧ aligned x i = true ∧ mode x i < 3 ∧ bundle x i ≠ 0 ∧
  Valid (bank x i) 36000 400 ∧ Valid (pitch x i) 18000 200 ∧
  receipts x i = true ∧
  ∀ (g : Evidence x (3*i)) (a : Evidence x (3*i+1))
    (o : mode x i = 2 → Evidence x (3*i+2)), Current g ∧ Current a ∧ ∀ h, Current (o h)

theorem release {x y i} (s : StepRule x y) (lane : i < 2)
    (sel : y 0 = UInt32.ofNat (i+1)) : Release x y i := by
  obtain ⟨u,clear,fields⟩ := selected s lane sel
  obtain ⟨l,iso,al,_,_,_,obs,id,_⟩ := qualified u
  obtain ⟨bankOk,pitchOk⟩ := limits u
  have r : receipts x i = true := by
    simp only [usable,trained,Bool.and_eq_true] at u
    exact u.1.1.1.2
  exact ⟨fields,l,clear,iso,al,obs,id,bankOk,pitchOk,r,
    fun g a o => (receipts_exact g a o).mp r⟩

theorem result_cases {x y} (s : StepRule x y) :
    chosenFields y = (0,0,0,0) ∨ Release x y 0 ∨ Release x y 1 := by
  have h := together s
  split at h
  · exact .inr (.inl (release s (by decide) (congrArg Prod.fst h)))
  · split at h
    · exact .inr (.inr (release s (by decide) (congrArg Prod.fst h)))
    · exact .inl h
end VSIM.Selection
