import vsim.selection.proof.Decision
open P4 GlideRV
namespace VSIM.Selection
set_option maxHeartbeats 5000000

theorem saved {x y} (s : StepRule x y) {i} (lane : i < 2) :
    high y i = raiseHigh x i ∧ alive y i = trained x i := by
  have h : high y i = raiseHigh x i := by
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact field s 16 (by decide)
    · exact field s 17 (by decide)
  have k : y (18+i) = flag (trained x i) := by
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact field s 18 (by decide)
    · exact field s 19 (by decide)
  exact ⟨h,by cases e : trained x i <;> simp [alive,k,e,flag]⟩

theorem contaminated {x y} (s : StepRule x y) {i} (lane : i < 2)
    (loss : receipts x i = false ∨ isolated x i = true ∨
      (missed x = true ∧ newer x i = false)) : alive y i = false := by
  rw [(saved s lane).2]
  rcases loss with h | h | ⟨h,k⟩
  · simp [trained,h]
  · simp [trained,h]
  · simp [trained,aligned,h,k]

def retired (k : W) (x : Words) (i : Nat) :=
  k < high x i ∨ (k = high x i ∧ alive x i = false)

theorem retirement {x y} (s : StepRule x y) {i} (lane : i < 2)
    {k} (old : retired k x i) : retired k y i := by
  unfold retired at *
  rw [(saved s lane).1,(saved s lane).2,raiseHigh]
  cases h : newer x i
  · simp only [Bool.false_eq_true,ite_false]
    rcases old with a|⟨a,b⟩
    · exact .inl a
    · exact .inr ⟨a,by simp [trained,aligned,b,h]⟩
  · simp only [newer,decide_eq_true_eq,UInt32.lt_iff_toNat_lt] at h
    simp only [ite_true,UInt32.lt_iff_toNat_lt,← UInt32.toNat_inj] at old ⊢
    omega

theorem Program.no_reuse {p : Program} {start xs x y i k} (lane : i < 2)
    (old : retired k start i) (path : p.Runs start xs x)
    (call : p.call x y) (sel : y 0 = UInt32.ofNat (i+1)) : k < epoch x i := by
  have r : retired k x i := by
    clear sel call
    induction path with
    | nil => exact old
    | push _ step ih => exact retirement (refines step) lane ih
  have a := (qualified (selected (refines call) lane sel).1).2.2.1
  simp only [aligned,newer,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  unfold retired at r
  rcases a with h | h
  · simp only [UInt32.lt_iff_toNat_lt,← UInt32.toNat_inj] at r h ⊢
    omega
  · rw [h.1.1.2]
    exact r.resolve_right (fun z => by rw [z.2] at h; simp at h)

-- After continuity breaks there must be a later, successful realignment.
theorem Program.realign {p : Program} {start xs last i} (lane : i < 2)
    (loss : alive start i = false) (path : p.Runs start xs last) (up : alive last i = true) :
    ∃ e ∈ xs, high e i < epoch e i ∧ repair e i = 1 ∧ trained e i = true := by
  induction path with
  | nil => simp [loss] at up
  | @push xs x y _ call ih =>
    rw [(saved (refines call) lane).2] at up
    have a := up
    simp only [trained,aligned,newer,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      beq_iff_eq] at a
    rcases a.1.1.1.2 with h|h
    · exact ⟨x,by simp,h.1,h.2,up⟩
    · obtain ⟨e,mem,k⟩ := ih h.1.1.1
      exact ⟨e,List.mem_append_left _ mem,k⟩

theorem locked {x y} (s : StepRule x y) (bad : lock x = true) :
    y 6 = 1 ∧ chosenFields y = (0,0,0,0) := by
  have l : y 6 = flag (lock x) := field s 6 (by decide)
  exact ⟨by rw [l,bad]; rfl,withhold s (.inr (by simp [usable,trained,bad]))⟩

theorem Program.sticky {p : Program} {start xs x y} (path : p.Runs start xs x)
    (bad : start 6 = 1) (call : p.call x y) : y 6 = 1 ∧ chosenFields y = (0,0,0,0) := by
  have h : x 6 = 1 := by
    clear call
    induction path with
    | nil => exact bad
    | push _ c ih => exact (locked (refines c) (by simp [lock,ih])).1
  exact locked (refines call) (by simp [lock,h])

theorem Program.ambiguity {p : Program} {start xs x} (path : p.Runs start xs x)
    (bad : start 20 = 1) (noResolution : ∀ e ∈ xs, agrees e = false ∧ basis e < 2) :
    x 20 = 1 ∧ chosenFields x = (0,0,0,0) ∨ xs = [] ∧ x 20 = 1 := by
  induction path with
  | nil => exact .inr ⟨rfl,bad⟩
  | @push xs a b _ c ih =>
    obtain ⟨no,small⟩ := noResolution a (by simp)
    have prev : a 20 = 1 := (ih (fun e m => noResolution e (List.mem_append_left _ m))).elim
      (fun h => h.1) (fun h => h.2)
    have u : unresolved a = true := by simp [unresolved,prev,no,small]
    have k : b 20 = flag (unresolved a) := field (refines c) 20 (by decide)
    exact .inl ⟨by rw [k,u]; rfl,withhold (refines c) (.inl u)⟩
end VSIM.Selection
