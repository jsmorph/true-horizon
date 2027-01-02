import vsim.proof.Correct
open P4 GlideRV
namespace VSIM
open Policy
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

-- One input snapshot per call. Only slots 0..17 link calls. The next
-- caller can replace every other word, including all scratch space.
inductive Path (start : Words) : List Words → Words → Prop
  | nil : Path start [] start
  | push {xs x y} : Path start xs x → GateRule x y → Path start (x::xs) y

theorem project {x y : Words} (h : GateRule x y) :
    y 0 = flag (allow x) ∧ y 3 = x 20 ∧ y 13 = generation x ∧
    y 14 = mode x ∧ y 15 = flag (lock x) ∧
    stamp y 16 = selectT (accepted x && !continuing x) (stamp x 28) (stamp x 16) := by
  simp only [GateRule,Gate.output,transition,List.cons.injEq] at h
  exact ⟨h.1,h.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    congr (congrArg Time.mk h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

def active (x : Words) := x 14 == 1 || x 14 == 2
def timely (x : Words) :=
  let gap := (stamp x 7).plus 500000
  (stamp x 21).earlier (stamp x 11) && !gap.earlier (stamp x 7) && !gap.earlier (stamp x 21)
def follows (x : Words) := timely x && live x && x 25 == x 6+1

-- Scan backwards through the input log to the start of the last clean
-- run. This predicate never reads the mode, generation or saved start.
def runStart : List Words → Option Time
  | [] => none
  | x::xs =>
    if sample x then
      if accepted x then
        if follows x then some ((runStart xs).getD (stamp x 28))
        else some (stamp x 28)
      else none
    else if timely x && live x then runStart xs else none

def span (first : Time) (x : Words) :=
  let bound := first.plus 200000
  !bound.earlier first && !(stamp x 26).earlier bound

def qualifies (xs : List Words) (x : Words) :=
  accepted x && follows x && ((runStart xs).any fun first => span first x)

def summary (x : Words) := if active x then some (stamp x 16) else none

theorem cont_eq (x : Words) : continuing x = (active x && follows x) := by
  simp only [continuing,running,current,active,follows,timely,Bool.and_assoc]
theorem keep_eq (x : Words) : retain x = (!sample x && active x && timely x && live x) := by
  simp only [retain,running,current,active,timely,Bool.and_assoc]

theorem history {b start xs x} (first : InitRule b start) (path : Path start xs x) :
    summary x = runStart xs := by
  induction path with
  | nil =>
    have h : start 14 = 0 := congrArg (fun l : List W => l[14]!) first
    simp [runStart,summary,active,h]
  | @push xs x y prev step ih =>
    obtain ⟨_,_,_,m,_,t⟩ := project step
    have a : active y = (accepted x || retain x) := by
      unfold active
      rw [m,mode]
      by_cases p : accepted x = true
      · simp only [p, ↓reduceIte];split <;> simp
      · simp only [p]
        by_cases k : retain x = true
        · have act := k
          rw [keep_eq] at act
          simp only [Bool.and_eq_true] at act
          simpa [p,k,active] using act.1.1.2
        · simp [k]
    simp only [runStart,← ih,summary,a,t,keep_eq,cont_eq]
    by_cases s : sample x = true
    · cases ha : accepted x <;> cases ac : active x <;> cases f : follows x <;>
        simp [s,selectT]
    · have h : accepted x = false := by simp [accepted,s]
      cases ac : active x <;> cases k : timely x <;> cases l : live x <;>
        simp [s,h,selectT]

theorem admitted_iff {b start xs x y} (first : InitRule b start) (path : Path start xs x)
    (step : GateRule x y) (isSample : sample x = true) :
    y 0 = 1 ↔ qualifies xs x = true := by
  have nq : query x = false := by
    have : x 19 = 1 := by simpa [sample] using isSample
    simp [query,this]
  rw [(project step).1]
  simp only [allow,nq,qualifies,← history first path,admit,ready,cont_eq,summary,span]
  cases a : active x <;> simp [flag,Bool.and_assoc]

-- A genuine receipt has nonzero generation g. Even without the receipt
-- intact, the old generation can never come back after a break.
def intact (x : Words) := eligible x && (!sample x || admit x)
def bound (g : W) (x : Words) := x 15 = 1 ∨ g ≤ x 3
def owns (g : W) (x : Words) := x 15 = 0 ∧ x 13 = g ∧ x 14 = 2

theorem progress {x : Words} (h : lock x = false) :
    x 15 = 0 ∧ x 3 < x 20 := by
  have k : x 15 = 0 ∧ identityOK x = true := by
    simp [lock] at h
    exact ⟨h.1.1.1,h.1.1.2⟩
  refine ⟨k.1,?_⟩
  obtain ⟨_,u,v⟩ : (x 2 == x 18 && !(x 2 == 0)) = true ∧ x 20 = x 3+1 ∧ x 20 ≠ 0 := by
    simpa [identityOK,and_assoc] using k.2
  have := UInt32.toNat_lt (x 3)
  rw [u] at v ⊢
  have nv : (x 3+1).toNat ≠ 0 := fun eq => v (UInt32.toNat_inj.mp eq)
  rw [UInt32.lt_iff_toNat_lt,UInt32.toNat_add]
  rw [UInt32.toNat_add] at nv
  change (x 3).toNat < ((x 3).toNat + 1) % 4294967296
  change ((x 3).toNat+1) % 4294967296 ≠ 0 at nv
  omega

theorem admission_ok {x : Words} (h : admit x = true) :
    sample x = true ∧ lock x = false ∧ accepted x = true ∧ ready x = true := by
  obtain ⟨a,r⟩ := Bool.and_eq_true_iff.mp h
  have p := a
  simp only [accepted,live,Bool.and_eq_true,Bool.not_eq_true'] at p
  exact ⟨p.1.1.1,p.1.1.2.2,a,r⟩

theorem issue {x y} (step : GateRule x y) (admitted : admit x = true)
    (fresh : eligible x = false) :
    x 20 ≠ 0 ∧ bound (x 20) y ∧ owns (x 20) y := by
  obtain ⟨_,s,g,m,l,_⟩ := project step
  obtain ⟨_,k,a,r⟩ := admission_ok admitted
  have p := (progress k).2
  have nz : x 20 ≠ 0 := by
    intro eq
    rw [eq,UInt32.lt_iff_toNat_lt] at p
    exact Nat.not_lt_zero _ p
  exact ⟨nz,Or.inr (by rw [s];exact UInt32.le_refl _),by
    simp [owns,g,m,l,k,flag,generation,admitted,fresh,mode,a,r]⟩

theorem keeps_bound {x y g} (step : GateRule x y) (b : bound g x) : bound g y := by
  obtain ⟨_,s,_,_,l,_⟩ := project step
  cases k : lock x
  · obtain ⟨z,u⟩ := progress k
    rcases b with h|h
    · simp [z] at h
    exact Or.inr (s.symm ▸ UInt32.le_trans h (UInt32.le_of_lt u))
  · exact Or.inl (by rw [l,k];rfl)

theorem continues_iff {x y g} (step : GateRule x y) (b : bound g x) (nz : g ≠ 0) :
    owns g y ↔ owns g x ∧ intact x = true := by
  obtain ⟨_,_,gen,m,l,_⟩ := project step
  cases k : lock x
  case true =>
    simp [owns,l,k,flag,intact,eligible,running,live]
  case false =>
    obtain ⟨z,u⟩ := progress k
    have ne : x 20 ≠ g := by
      rcases b with h|h
      · simp [z] at h
      · intro eq
        rw [eq] at u
        exact UInt32.lt_irrefl g (UInt32.lt_of_le_of_lt h u)
    by_cases a : admit x = true
    · obtain ⟨_,_,pass,r⟩ := admission_ok a
      by_cases e : eligible x = true
      · have e2 := (Bool.and_eq_true_iff.mp e).2
        simp only [beq_iff_eq] at e2
        simp [owns,intact,gen,m,l,generation,mode,a,e,z,k,flag,pass,r,e2]
      · simp [owns,intact,gen,l,generation,a,e,k,ne]
    · by_cases q : sample x = true
      · simp [owns,intact,gen,generation,a,q,retain,Ne.symm nz]
      · have no : accepted x = false := by simp [accepted,q]
        cases r : running x <;>
          simp [owns,intact,gen,m,l,generation,mode,a,no,q,eligible,retain,r,z,k,flag,Ne.symm nz]

theorem unbroken_iff {start xs x g} (path : Path start xs x)
    (b : bound g start) (nz : g ≠ 0) (own : owns g start) :
    bound g x ∧ (owns g x ↔ ∀ e ∈ xs, intact e = true) := by
  induction path with
  | nil => exact ⟨b,by simp [own]⟩
  | @push xs x y prev step ih =>
    refine ⟨keeps_bound step ih.1,?_⟩
    rw [continues_iff step ih.1 nz,ih.2]
    simp [and_comm]

-- Receipt integrity and provenance are caller obligations. This predicate
-- leaves generation, age, current eligibility and revocation to the machine.
def consistent (x : Words) :=
  x 34 = x 2 ∧ x 36 ≠ 0 ∧ x 36 ≤ x 6

theorem use_iff {start xs x y g} (path : Path start xs x)
    (b : bound g start) (nz : g ≠ 0) (own : owns g start)
    (step : GateRule x y) (req : x 19 = 3) (idOK : consistent x) (orig : x 35 = g) :
    y 0 = 1 ↔ (∀ e ∈ xs, intact e = true) ∧ running x = true ∧
      (stamp x 37).us ≤ (stamp x 21).us ∧ (stamp x 21).us < (stamp x 39).us := by
  rw [← (unbroken_iff path b nz own).2,(project step).1]
  have s : sample x = false := by simp [sample,req]
  have a : admit x = false := by simp [admit,accepted,s]
  have q : query x = true := by simp [query,req]
  have seq : ¬x 6 < x 36 := by
    have h := idOK.2.2
    exact UInt32.not_lt.mpr h
  have pass : flag (allow x) = 1 ↔ allow x = true := by cases allow x <;> decide
  rw [pass]
  cases r : running x
  · simp [allow,a,q,eligible,r]
  · have k := (Bool.and_eq_true_iff.mp r).2
    have ok : lock x = false := by simp [live] at k;exact k.2
    have z := (progress ok).1
    have later (m n : Time) : m.earlier n = false ↔ n.us ≤ m.us := by
      rw [← Bool.not_eq_true,Time.lt_iff,Nat.not_lt]
    simp [allow,a,q,eligible,r,receipt,owns,idOK.1,idOK.2.1,seq,orig,z,
      later,Time.lt_iff]
    grind
end VSIM
