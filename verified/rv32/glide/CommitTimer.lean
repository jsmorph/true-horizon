import rv32.glide.CommitOps
open P4
namespace GlideRV.Bridge.Glue.Flow.Commit
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {f : Bool}

def runner (s : State) (f : Bool) := load32 s.mem (regs s 27+(packet f+140))
def pairSaved (s : State) (f : Bool) :=
  patch s.mem (regs s 27+(record f+2)) (runner s f) 2

theorem rival (σ : Nat → W) (inst : Installed f code) (pc : s.pc = other f)
    (map : Access p f (regs s 27)) :
    ∃ t, Steps p σ code s t 4 ∧ Fixed s t ∧ t.mem = pairSaved s f ∧
      t.pc = if regs s 15 = 2 then other f+14 else stopPC f := by
  let a := next s 13 (runner s f)
  let b := Short.eval (.li 14 2) a
  let c := halfStore b (record f+2) 13
  let d := {c with pc := if regs s 15 = 2 then other f+14 else stopPC f}
  have one : Steps p σ code s a 1 :=
    lw (k:=140) (d:=13) inst pc (by cases f <;> decide +kernel)
      (by cases f <;> decide +kernel) (map.words 140 (by decide))
  have two : Steps p σ code a b 1 :=
    step (i:=.base (.regular (.half (.li 14 2)))) (pc:=other f+4) inst
      (congrArg (·+4) pc) (by cases f <;> decide +kernel) rfl
  have three : Steps p σ code b c 1 :=
    sh (d:=13) (k:=record f+2) (pc:=other f+6) inst
      (by change s.pc+4+2 = _;rw [pc];cases f <;> rfl)
      (by cases f <;> decide +kernel) (map.ids _ (.inr rfl))
  have here : c.pc = other f+10 := by change s.pc+4+2+4 = _;rw [pc];cases f <;> rfl
  have four : Steps p σ code c d 1 := by
    apply step (i:=.base (.regular (.full (branch2 f)))) inst here (by cases f <;> decide +kernel)
    have cond : (c.x 15 ≠ c.x 14) ↔ regs s 15 ≠ 2 := Iff.rfl
    by_cases z : regs s 15 = 2
    · have no := mt cond.mp (fun bad => bad z)
      simp only [d,ite_eq_left z]
      cases f <;> simp only [effect,Listed.effect,Geo.executeI,branch2,Bool.false_eq_true,
        ↓reduceIte,exec,no,here] <;> rfl
    · have yes := cond.mpr z
      simp only [d,ite_eq_right z]
      cases f <;> simp only [effect,Listed.effect,Geo.executeI,branch2,Bool.false_eq_true,
        ↓reduceIte,exec,here] <;> rw [ite_eq_left yes] <;> rfl
  exact ⟨d,((one.join two).join three).join four,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl⟩

theorem write_time (σ : Nat → W) (inst : Installed f code) (pc : s.pc = other f+14)
    (map : Access p f (regs s 27)) :
    ∃ t, Steps p σ code s t 2 ∧ Fixed s t ∧ t.pc = stopPC f ∧
      t.mem = store32 s.mem (regs s 27+(record f+4)) (regs s 9) := by
  let a := {s with pc := s.pc+4,mem := store32 s.mem (regs s 27+(record f+4)) (regs s 9)}
  let b := {a with pc := stopPC f}
  have one : Steps p σ code s a 1 := by
    apply step (i:=.base (.regular (.full (stamp f)))) inst pc (by cases f <;> decide +kernel)
    have h : Stream.Readable p (s.x 27+(record f+4)) := by
      have eq : record f+4 = packet f+300 := by cases f <;> rfl
      rw [eq];exact map.words _ (by decide)
    cases f
    · have off : sext 12 ((39:Fin 128).val*32+(0:Fin 32).val) = record false+4 := rfl
      rw [effect,Listed.effect,Geo.executeI,stamp,ite_eq_right (by decide),exec,off,
        storeWord,ite_eq_right (fun ne => ne h.1),ite_eq_right
        (show ¬p.device _ = true from by rw [h.2.1];decide),ite_eq_left h.2.2]
      rfl
    · have off : sext 12 ((10:Fin 128).val*32+(24:Fin 32).val) = record true+4 := rfl
      rw [effect,Listed.effect,Geo.executeI,stamp,ite_eq_left rfl,exec,off,
        storeWord,ite_eq_right (fun ne => ne h.1),ite_eq_right
        (show ¬p.device _ = true from by rw [h.2.1];decide),ite_eq_left h.2.2]
      rfl
  have here : a.pc = other f+18 := by change s.pc+4 = _;rw [pc];cases f <;> rfl
  have two : Steps p σ code a b 1 := by
    apply step (i:=.base (back f)) inst here (by cases f <;> decide +kernel)
    cases f
    · rw [effect,back,ite_eq_right (by decide),Listed.effect,here];rfl
    · rw [effect,back,ite_eq_left rfl,Listed.effect,Geo.executeI,exec,here]
      rw [show other true+18+jOffset 1 280 0 255 = stopPC true by decide +kernel];rfl
  exact ⟨b,one.join two,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl⟩

end GlideRV.Bridge.Glue.Flow.Commit
