import rv32.glide.Blocks
open P4
namespace GlideRV.Stream
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

-- The layout check fixes both branch destinations using the actual decoded
-- offsets. No fetch assumption is required beyond the extracted image.
def jumpPC (top : W) (l : Loop) := follows (top+4) (l.step++bump)
def exitPC (top : W) (l : Loop) := jumpPC top l + 4
def BodyOK (c : Code) (top : W) (l : Loop) :=
  clean l.step = true ∧
  (c top).bind decode = some get ∧
  placed c (top+4) (l.step++bump) = true ∧
  (c (jumpPC top l)).bind decode = some (again l) ∧
  dest (jumpPC top l) (again l) = top ∧ top%2 = 0

def Layout (c : Code) (pc : W) (l : Loop) :=
  let test := follows pc l.start
  let top := test+4
  clean l.start = true ∧ placed c pc l.start = true ∧
  (c test).bind decode = some (enter l) ∧
  dest test (enter l) = exitPC top l ∧ exitPC top l%2 = 0 ∧
  BodyOK c top l ∧ installed c (exitPC top l) l.finish = true

instance (c : Code) (pc : W) (l : Loop) : Decidable (Layout c pc l) := by
  unfold Layout BodyOK; dsimp only; infer_instance

theorem inc {l : Loop} (h : clean l.step = true) (r : Regs) (w : W) :
    cycle l r w 16 = r 16 + 4294967295 ∧ cycle l r w 17 = r 17 + 4 := by
  obtain ⟨a,b⟩ := clean_eval l.step (input r w) h
  simp only [cycle,eval_append]
  simp [bump,evaluate,Op.write,Op.result,sext,a,b,input]

variable {part full : Code} {l : Loop}

theorem iterate (p : Platform) (σ : Nat → W) (ext : Includes part full)
    (top : W) (ok : BodyOK part top l) (xs : List W) (s : State)
    (here : s.pc = if xs = [] then exitPC top l else top)
    (count : (regs s 16).toNat = xs.length)
    (data : ArrayAt p s.mem (regs s 17) xs) :
    ∃ t, run p σ full (xs.length * (l.step.length+4)) s = some t ∧
      t.pc = exitPC top l ∧ Same s t ∧ regs t = xs.foldl (cycle l) (regs s) := by
  induction xs generalizing s with
  | nil =>
    simp at here
    exact ⟨s,by simp [run],here,⟨rfl,rfl,rfl,fun _ _ => rfl⟩,rfl⟩
  | cons w xs ih =>
    simp at here
    rw [List.length_cons] at count
    rw [ArrayAt] at data
    obtain ⟨a,ra,pa,sa,va⟩ := readOne p σ ext s (by rw [here]; exact ok.2.1) data.1
    rw [data.2.1] at va
    obtain ⟨b,rb,pb,sb,vb⟩ := block p σ ext a (l.step++bump)
      (by rw [pa,here];exact ok.2.2.1)
    rw [pa,here] at pb
    change b.pc = jumpPC top l at pb
    have v : regs b = cycle l (regs s) w := by rw [vb,va];rfl
    have rb' := branchStep p σ ext b true (4*(l.step.length+3)) top
      (by rw [pb];exact ok.2.2.2.1) (by rw [pb];exact ok.2.2.2.2.1) ok.2.2.2.2.2
    have same := keep sa sb
    obtain ⟨i,j⟩ := inc (l := l) ok.1 (regs s) w
    have cnt : (regs b 16).toNat = xs.length := by
      have bound := (regs s 16).toNat_lt
      rw [v,i,UInt32.toNat_add]
      simp only [UInt32.reduceToNat]; omega
    have zero : regs b 16 = 0 ↔ xs = [] := by
      rw [← UInt32.toNat_inj,cnt]; simp
    simp only [↓reduceIte,zero,pb] at rb'
    let next := toPC b (if xs = [] then exitPC top l else top)
    have rest : ArrayAt p next.mem (regs next 17) xs := by
      change ArrayAt p b.mem (regs b 17) xs
      rw [← same.1,v,j];exact data.2.2
    obtain ⟨t,rt,pt,st,vt⟩ := ih next rfl cnt rest
    refine ⟨t,?_,pt,keep same (keep (pcSame b _) st),?_⟩
    · have step1 : run p σ full 1 b = some next := rb'
      have steps1 := combine (combine (combine ra rb) step1) rt
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      rw [show 1 + (l.step ++ bump).length + 1 = l.step.length+4 by simp [bump];omega] at steps1
      exact steps1
    · rw [vt,List.foldl_cons]
      change xs.foldl _ (regs b) = _
      rw [v]

theorem returnCode (ext : Includes part full) (pc : W) (xs : body)
    (h : installed part pc xs = true) : installed full pc xs = true := by
  induction xs generalizing pc with
  | nil =>
    simp only [installed,decide_eq_true_eq] at h ⊢
    exact loadInstr ext h
  | cons i xs ih =>
    simp only [installed,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1,loadInstr ext h.1.2⟩,ih _ h.2⟩

theorem terminates (p : Platform) (σ : Nat → W) (ext : Includes part full)
    (xs : List W) (s : State) (layout : Layout part s.pc l) (addr : Address s)
    (count : (regs s 16).toNat = xs.length)
    (data : ArrayAt p s.mem (regs s 17) xs) :
    ∃ t, run p σ full (steps l xs.length) s = some t ∧
      t.pc = s.x 1 ∧ Same s t ∧ regs t = compute l (regs s) xs := by
  let top := follows s.pc l.start + 4
  obtain ⟨cleanStart,initOK,testOK,destOK,align,bodyOK,finishOK⟩ := layout
  obtain ⟨a,ra,pa,sa,va⟩ := block p σ ext s l.start initOK
  obtain ⟨i,j⟩ := clean_eval l.start (regs s) cleanStart
  have test := branchStep p σ ext a false (4*(l.step.length+5)) (exitPC top l)
    (by rw [pa];exact testOK) (by rw [pa];exact destOK) align
  have zero : regs a 16 = 0 ↔ xs = [] := by
    rw [va,i,← UInt32.toNat_inj,count];simp
  let next := toPC a (if xs = [] then exitPC top l else top)
  have test1 : run p σ full 1 a = some next := by
    simp only [zero,Bool.false_eq_true,↓reduceIte,pa] at test; exact test
  have cnt : (regs next 16).toNat = xs.length := by
    change (regs a 16).toNat = _; rw [va,i,count]
  have arr : ArrayAt p next.mem (regs next 17) xs := by
    change ArrayAt p a.mem (regs a 17) xs; rw [va,j,← sa.1];exact data
  obtain ⟨b,rb,pb,sb,vb⟩ := iterate p σ ext top bodyOK xs next rfl cnt arr
  have same := keep sa (keep (pcSame a _) sb)
  have raEq : s.x 1 = b.x 1 := same.2.2.2 1 (by decide)
  obtain ⟨t,rt,pt,st,vt⟩ := runs p σ full l.finish b
    (by rw [pb]; exact returnCode ext _ _ finishOK) (by unfold Address;rw [← raEq];exact addr)
  refine ⟨t,combine (combine (combine ra test1) rb) rt,pt.trans raEq.symm,keep same st,?_⟩
  rw [vt,vb]
  change evaluate _ (xs.foldl _ (regs a)) = _
  rw [va]; rfl
end GlideRV.Stream
