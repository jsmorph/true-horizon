import rv32.glide.BallotGate
import rv32.glide.Target
import rv32.glide.Observation
open P4
namespace GlideRV.Bridge.Glue
set_option maxHeartbeats 3100000
set_option maxRecDepth 7500

def rejected := forward.guard.pc + bOffset 1 9 14 1

theorem forward_checked :
    forward.watch.good = true ∧ forward.watch.target = Target.pc ∧
    forward.alert.good = true ∧ forward.alert.target = address ∧
    forward.guard.ok 4 = true ∧ forward.move.ok 2 = true ∧ forward.arg.ok 2 = true ∧
    forward.guard.pc = forward.watch.pc + 4 ∧ forward.move.pc = forward.guard.pc + 4 ∧
    forward.arg.pc = forward.move.pc + 2 ∧ forward.alert.pc = forward.arg.pc + 2 ∧
    forward.guard.word.bind decode = some (.beq 10 0 1 9 14 1) ∧
    forward.move.word.bind short = some (.mv 11 21) ∧
    forward.arg.word.bind short = some (.mv 10 27) ∧
    rejected%2 = 0 ∧ rejected ≠ forward.alert.pc ∧ rejected ≠ address := by decide +kernel

structure WatchCode (code : Code) : Prop where
  linked : Target.Installed code
  watch : here forward.watch code
  guard : forward.guard.loaded code
  move : forward.move.loaded code
  arg : forward.arg.loaded code
  alert : here forward.alert code

variable {p : Platform} {σ : Nat → W} {code : Code} {s t : State}

private theorem after (win : WatchCode code) (ret : t.pc = forward.watch.pc+4) :
    let u := {t with pc := if regs t 10 = 0 then rejected else forward.guard.pc+4}
    Path p σ code t u := by
  obtain ⟨_,_,_,_,_,_,_,first,_,_,_,dec,_,_,even,_⟩ := forward_checked
  have word : (code t.pc).bind decode = some (.beq 10 0 1 9 14 1) := by
    rw [ret,←first,win.guard];exact dec
  apply single
  rw [one word]
  change (if regs t 10 = 0 then jump t (t.pc + bOffset 1 9 14 1)
    else some {t with pc := t.pc+4}) = _
  rw [ret,←first]
  split
  · exact ite_eq_left even
  · rfl

private theorem change_pc (u : State) (a : W) (i : Nat) : regs {u with pc := a} i = regs u i := rfl

theorem failed (win : WatchCode code) (pc : s.pc = forward.watch.pc)
    (layout : Layout (Target.context p σ code (entered forward.watch s))) (score : W)
    (src : Source (Target.context p σ code (entered forward.watch s)) (regs s 11+24) score)
    (bad : ¬Target.valid score (regs s 12)) :
    ∃ u, Path p σ code s u ∧ u.pc = rejected ∧ regs u 10 = 0 ∧
      load32 u.mem (regs s 10+4) = 0 ∧ load32 u.mem (regs s 10+16) = 0 := by
  obtain ⟨go,ra,ret,_⟩ := transfer forward_checked.1 p σ code s pc win.watch
  obtain ⟨t,ran,pos,flag,mem,_⟩ := Target.target_image p σ code _ score win.linked
    forward_checked.2.1 ra layout src
  have zero : regs t 10 = 0 := flag.trans (ite_eq_right bad)
  have step := after (p:=p) (σ:=σ) win (pos.trans ret)
  simp only [zero,↓reduceIte] at step
  refine ⟨{t with pc := rejected},.join (single go) (.join (.full ran) step),rfl,?_,?_,?_⟩
  · rw [change_pc]
    exact zero
  · exact (mem.slots 1 (by exact of_decide_eq_true rfl)).trans
      (show score * (if Target.valid score (regs s 12) then (1 : W) else 0) = 0 by simp [bad])
  · exact (mem.slots 4 (by exact of_decide_eq_true rfl)).trans
      (show regs s 12 * (if Target.valid score (regs s 12) then (1 : W) else 0) = 0 by simp [bad])

structure Delivered (p : Platform) (σ : Nat → W) (code : Code) (s v : State) (score : W) : Prop where
  path : Path p σ code s v
  here : v.pc = address
  ra : Address v
  state : regs v 10 = regs s 27
  ptr : regs v 11 = regs s 10
  sp : regs v 2 = regs s 2
  ready : Target.valid score (regs s 12)
  margin : (context p σ code v).input 1 = score
  seconds : (context p σ code v).input 4 = regs s 12
  same : ∀ j, j < 13 → j ≠ 1 → j ≠ 4 →
    (context p σ code v).input j = load32 s.mem (regs s 10 + UInt32.ofNat (4*j))

theorem target_gate (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (win : WatchCode code) (pc : s.pc = forward.watch.pc)
    (base : regs s 21 = regs s 10)
    (layout : Layout (Target.context p σ code (entered forward.watch s))) (score : W)
    (src : Source (Target.context p σ code (entered forward.watch s)) (regs s 11+24) score)
    (ok : Target.valid score (regs s 12)) :
    ∃ v, Delivered p σ code s v score := by
  obtain ⟨checked,callee,notify,dest,_,_,_,_,a,b,c,_,mv,arg,_⟩ := forward_checked
  obtain ⟨go,ra,ret,_⟩ := transfer checked p σ code s pc win.watch
  let start := entered forward.watch s
  obtain ⟨t,ran,pos,flag,mem,kept⟩ := Target.target_image p σ code start score win.linked
    callee ra layout src
  have one : regs t 10 = 1 := flag.trans (ite_eq_left ok)
  have step := after (p:=p) (σ:=σ) win (pos.trans ret)
  simp only [one,show (1:W) ≠ 0 by decide,↓reduceIte,←a] at step
  let t' := {t with pc := forward.move.pc}
  let u := Short.eval (.mv 11 21) t'
  let z := Short.eval (.mv 10 27) u
  have m1 : Path p σ code t' u := .half (by change (code forward.move.pc).bind short = _
                                            rw [win.move];exact mv)
  have m2 : Path p σ code u z := .half (by
    change (code (forward.move.pc+2)).bind short = _
    rw [←b,win.arg];exact arg)
  have pos' : z.pc = forward.alert.pc := by
    change forward.move.pc+2+2 = _;rw [←b,←c]
  obtain ⟨jump,link,_,_,_⟩ := transfer notify p σ code z pos' win.alert
  let v := entered forward.alert z
  have ptr : regs v 11 = regs s 10 := (kept 21 (by decide) (by decide)).trans base
  have atWord (i : Nat) (hi : i < 13) : (context p σ code v).input i =
      Target.resulting (Target.context p σ code start).input score (regs s 12) i := by
    have slot : (context p σ code v).slot i = (Target.context p σ code start).slot i := by
      simp only [Context.slot,context,Target.context,hi,↓reduceIte,ptr]
      rfl
    rw [Context.input,slot]
    exact mem.slots i (show i < 13 from hi)
  refine ⟨v,.join (single go) (.join (.full ran) (.join step (.join m1 (.join m2 (single jump))))),
    dest,link,kept 27 (by decide) (by decide),ptr,kept 2 (by decide) (by decide),ok,?_,?_,?_⟩
  · rw [atWord 1 (by decide)]
    simp [Target.resulting,save,ok]
  · rw [atWord 4 (by decide)]
    simp [Target.resulting,save,ok]
  · intro j hj h1 h4
    rw [atWord j hj]
    simp only [Target.resulting,save,ite_eq_right h1,ite_eq_right h4,Context.input,Context.slot,
      Target.context,hj,↓reduceIte]
    rfl

end GlideRV.Bridge.Glue
