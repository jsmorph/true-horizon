import rv32.glide.Supply
import rv32.glide.Windows
open P4
namespace GlideRV.Bridge.Glue
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

def owner (f : Bool) : Fin 32 := if f then 20 else 21
def displacement (f : Bool) : Fin 4096 := if f then 292 else 1196

def Pairing.good (g : Pairing) (f : Bool) : Bool :=
  g.post.good && g.post.target == Fill.pc && g.vote.good && g.vote.target == Choose.address &&
  g.move.ok 2 && g.arg.ok 4 && g.move.pc == g.post.pc+4 && g.arg.pc == g.move.pc+2 &&
  g.vote.pc == g.arg.pc+4 && g.move.word.bind short == some (.mv 10 (owner f)) &&
  decide (g.arg.word.bind decode = some (.addi 11 27 (displacement f)))

theorem both (f : Bool) : (gate f).good f = true := by cases f <;> decide +kernel

structure Loaded (g : Pairing) (code : Code) : Prop where
  post : here g.post code
  move : g.move.loaded code
  arg : g.arg.loaded code
  vote : here g.vote code

variable {p : Platform} {σ : Nat → W} {code : Code} {s : State}

-- The two C++ paths have different saved base registers and different
-- offsets within the enclosing object. Neither writes memory on the way.
theorem resume {g : Pairing} {f : Bool} (valid : g.good f = true) (inCode : Loaded g code)
    (t : State) (pos : t.pc = g.post.pc+4) :
    ∃ u, Path p σ code t u ∧ u.pc = Choose.address ∧ Address u ∧ u.mem = t.mem ∧
      regs u 10 = t.x (owner f) ∧ regs u 11 = t.x 27 + sext 12 (displacement f).val ∧
      regs u 2 = regs t 2 ∧ u.x 1 = g.vote.pc+4 ∧
      regs u 27 = regs t 27 ∧ regs u 20 = regs t 20 ∧ regs u 9 = regs t 9 ∧ regs u 18 = regs t 18 := by
  simp only [Pairing.good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,vote⟩,toVote⟩,_⟩,_⟩,first⟩,second⟩,third⟩,mv⟩,arg⟩ := valid
  let a := Short.eval (.mv 10 (owner f)) t
  have move : Path p σ code t a := .half (by rw [pos,←first,inCode.move];exact mv)
  have pc : a.pc = g.arg.pc := by change t.pc+2 = _;rw [second,first,pos]
  let b := {a.setX 11 (a.x 27 + sext 12 (displacement f).val) with pc := a.pc+4}
  have set : step p σ code a = some b := by
    have found : (code a.pc).bind decode = some (.addi 11 27 (displacement f)) := by
      rw [pc,inCode.arg];exact arg
    rw [one found];rfl
  have here : b.pc = g.vote.pc := by change a.pc+4 = _;rw [pc,third]
  obtain ⟨go,ra,ret,same,_⟩ := transfer vote p σ code b here inCode.vote
  exact ⟨_,.join move (.join (single set) (single go)),toVote,ra,same,rfl,rfl,rfl,ret,rfl,rfl,rfl,rfl⟩

structure Ballot (p : Platform) (σ : Nat → W) (code : Code) (g : Pairing) (s : State)
    (xs : List Fill.Row) (ys : List Fill.Cell) (os : List (Option Offer)) (u : State) : Prop where
  path : Path p σ code s u
  address : u.pc = Choose.address
  ra : Address u
  base : regs u 10 = regs s 10
  keys : regs u 11 = regs s 10+248
  sp : regs u 2 = regs s 2
  ret : u.x 1 = g.vote.pc+4
  panel : regs u 27 = regs s 27
  watched : regs u 20 = regs s 20
  clock : regs u 9 = regs s 9
  result : regs u 18 = regs s 18
  outside : ∀ x, (∀ j, j < (Fill.context p σ code (entered g.post s)).size →
    ¬ x-(Fill.context p σ code (entered g.post s)).slot j < 4) → u.mem x = s.mem x
  represents : Fill.Represents (Fill.context p σ code (entered g.post s)) xs ys os
  supplied : Fill.Supplied (Choose.context p σ code u) ys os
  timers : let q := Choose.context p σ code u
           q.input 1 = Fill.settled (regs s 13) 0 0 ys ∧
           q.input 2 = Fill.settled (regs s 14) 0 0 ys ∧ q.input 3 = regs s 15 ∧ q.input 4 = regs s 16

theorem ballot_image (p : Platform) (σ : Nat → W) (code : Code) (s : State) (f : Bool)
    (win : Loaded (gate f) code) (inc : Fill.Installed code) (rank : Rank.Installed code)
    (pc : s.pc = (gate f).post.pc) (base : s.x (owner f) = regs s 10)
    (member : s.x 27 + sext 12 (displacement f).val = regs s 10 + 248)
    (layout : Layout (Fill.context p σ code (entered (gate f).post s)))
    (n : W) (xs : List Fill.Row)
    (pub : Fill.Published (Fill.context p σ code (entered (gate f).post s)) n xs)
    (apart : ∀ u, regs u 10 = regs s 10 → regs u 11 = regs s 10+248 → regs u 2 = regs s 2 →
        Fill.Clearance (Choose.context p σ code u)) :
    ∃ ys os u, Ballot p σ code (gate f) s xs ys os u := by
  have valid := both f
  have linked : (gate f).post.good = true ∧ (gate f).post.target = Fill.pc := by
    cases f <;> decide +kernel
  obtain ⟨go,ra,ret,_⟩ := transfer linked.1 p σ code s pc win.post
  obtain ⟨ys,w,k,t,ran,pos,built,kept⟩ :=
    Fill.fill_image p σ code _ inc rank linked.2 ra layout n xs pub
  obtain ⟨u,path,here,addr,mem,out,ptr,sp,back,panel,target,clock,result⟩ := resume (p:=p) (σ:=σ) valid win t (pos.trans ret)
  have other : t.x (owner f) = s.x (owner f) := by
    cases f
    · exact kept 21 (by decide) (by decide)
    · exact kept 20 (by decide) (by decide)
  have reg : t.x 27 = s.x 27 := kept 27 (by decide) (by decide)
  have bp := out.trans (other.trans base)
  have kp := ptr.trans ((congrArg (· + sext 12 (displacement f).val) reg).trans member)
  have stack : regs u 2 = regs s 2 := sp.trans (kept 2 (by decide) (by decide))
  obtain ⟨os,r⟩ := Fill.offers built.sequence
  obtain ⟨keys,timers⟩ := Fill.supply_image built r pub.bound layout mem bp kp (apart u bp kp stack)
  exact ⟨ys,os,u,.mk (.join (single go) (.join (.full ran) path)) here addr bp kp stack back
    (panel.trans reg) (target.trans (kept 20 (by decide) (by decide)))
    (clock.trans (kept 9 (by decide) (by decide))) (result.trans (kept 18 (by decide) (by decide)))
    (fun x hx => (congrFun mem x).trans (built.mem.outside x hx)) r keys timers⟩

theorem Ballot.decision {g xs ys os u} (b : Ballot p σ code g s xs ys os u)
    (inc : Choose.Installed code) (l : Layout (Choose.context p σ code u)) :
    let q := Choose.context p σ code u
    ∃ (r : Choose.Record q.input (ys.map Fill.Cell.key)) (t : State),
      Path p σ code s t ∧ Choose.Returned q (Choose.steps (ys.map Fill.Cell.key).length) r t ∧
      Choose.Decision q.input r os := by
  obtain ⟨r,t,h,d⟩ := selection_image p σ code u inc b.address b.ra l _ b.supplied.keys os b.supplied.table
  exact ⟨r,t,.join b.path (.full h.ran),h,d⟩

end GlideRV.Bridge.Glue
