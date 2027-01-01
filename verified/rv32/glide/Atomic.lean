import rv32.glide.Octets
import rv32.glide.Channel
import rv32.glide.Ports
open P4 GlideRV.Channel
namespace GlideRV.Bridge
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

def mailbox (p : Platform) (σ : Nat → W) (code : Code) (s : State) : Context :=
  ⟨p,σ,code,s,10,1,0⟩

variable {p : Platform} {σ : Nat → W} {code : Code} {s : State}

theorem At.exchange {pc n r m} (h : At (mailbox p σ code s) pc n r m)
    (layout : Layout (mailbox p σ code s)) (value : W)
    (found : (code pc).bind decode = some (.swap 10 10 11))
    (addr : r 10 = some (regs s 10)) (input : r 11 = some value) :
    At (mailbox p σ code s) (pc+4) (n+1) (put r 10 (m 0)) (save m 0 value) := by
  obtain ⟨u,ran,rfl,f,z⟩ := h
  have a : u.x 10 = regs s 10 := f 10 (by decide) _ addr
  have v : u.x 11 = value := f 11 (by decide) _ input
  let c := mailbox p σ code s
  have slot : c.slot 0 = regs s 10 := UInt32.add_zero _
  obtain ⟨al,dev,ok,_⟩ := layout.normal 0 (by exact Nat.zero_lt_one)
  have eq : u.x 10 = c.slot 0 := a.trans slot.symm
  have st : step p σ code u =
      some {u.setX 10 (m 0) with mem := store32 u.mem (c.slot 0) value, pc := u.pc+4} := by
    rw [one found]
    have normal : c.slot 0 % 4 = 0 ∧ p.device (c.slot 0) = false ∧ p.mapped (c.slot 0) 4 = true :=
      ⟨al,dev,ok⟩
    have val : load32 u.mem (c.slot 0) = m 0 := z.slots 0 Nat.zero_lt_one
    simp only [exec,eq,v,ite_eq_left normal,val]
  refine ⟨_,advance ran st,rfl,update f (d := 10) (by decide) (m 0) (u.pc+4),?_,?_,z.trace,z.reads⟩
  · intro j hj
    change j < 1 at hj
    have : j = 0 := by omega
    subst j
    exact Dwell.load_same _ _ _
  · intro a ha
    change store32 u.mem (c.slot 0) value a = _
    rw [store32,ite_eq_right (ha 0 Nat.zero_lt_one)]
    exact z.outside a ha

structure Transfer (p : Platform) (σ : Nat → W) (code : Code) (s t : State) (steps : Nat)
    (result next : W) : Prop where
  ran : run p σ code steps s = some t
  returned : t.pc = s.x 1
  value : regs t 10 = result
  token : load32 t.mem (regs s 10) = next
  other : ∀ a, ¬ a - regs s 10 < 4 → t.mem a = s.mem a
  trace : t.trace = s.trace
  reads : t.reads = s.reads
  kept : ∀ i, i < 32 → i ≠ 5 → i ≠ 10 → i ≠ 11 → regs t i = regs s i

private theorem complete {n r m out} (h : At (mailbox p σ code s) (s.x 1) n r m)
    (value : r 10 = some out)
    (keep : ∀ i, i < 32 → i ≠ 5 → i ≠ 10 → i ≠ 11 → r i = some (regs s i)) :
    ∃ t, Transfer p σ code s t n out (m 0) := by
  obtain ⟨t,ran,pc,f,z⟩ := h
  have slot : (mailbox p σ code s).slot 0 = regs s 10 := UInt32.add_zero _
  refine ⟨t,ran,pc,f 10 (by decide) _ value,by rw [←slot];exact z.slots 0 Nat.zero_lt_one,
    ?_,z.trace,z.reads,fun i hi a b d => f i hi _ (keep i hi a b d)⟩
  intro a ha
  apply z.outside
  intro i hi
  change i < 1 at hi
  rw [show i = 0 by omega,slot]
  exact ha

variable {α : Type} (b : Box α)
theorem publish_image (x : α) (safe : Safe b)
    (inc : Publish.Installed code) (pc : s.pc = Publish.pc) (ra : Address s)
    (l : Layout (mailbox p σ code s)) (owner : regs s 11 = b.back)
    (pending : load32 s.mem (regs s 10) = token b) :
    Safe (sent b x) ∧ (sent b x).data b.front = b.data b.front ∧
    (sent b x).data (sent b x).middle = x ∧
    ∃ t, Transfer p σ code s t 4 (sent b x).back (token (sent b x)) := by
  obtain ⟨ok,tag,idx,stable,latest⟩ := publish_rule b safe x
  refine ⟨ok,stable,latest,?_⟩
  let c := mailbox p σ code s
  have h := start (c := c) pc
  have a := h.alu .ori 11 11 0 4 (regs s 11) 0 (Publish.d0 inc) (by decide) rfl rfl
  have d := a.exchange l (regs s 11 ||| 4) (Publish.d1 inc) rfl rfl
  have e := d.alu .andi 10 10 0 3 (c.input 0) 0 (Publish.d2 inc) (by decide) rfl rfl
  have final := e.finish ra (Publish.d3 inc) rfl
  have loaded : c.input 0 = token b := by
    rw [Context.input,show c.slot 0 = regs s 10 from UInt32.add_zero _]
    exact pending
  rw [idx,tag,←loaded,←owner]
  apply complete final rfl
  intro i _ _ b d
  simp [put,b,d,c,mailbox]


-- The polling load does not take ownership. Expose the exact state just
-- before AMOSWAP so a producer can publish between the two instructions.
theorem poll_image (safe : Safe b) (inc : Take.Installed code) (pc : s.pc = Take.pc)
    (ra : Address s) (l : Layout (mailbox p σ code s))
    (pending : load32 s.mem (regs s 10) = token b) :
    (b.fresh = false → ∃ t, Transfer p σ code s t 5 0 (token b)) ∧
    (b.fresh = true → ∃ u, run p σ code 3 s = some u ∧ u.pc = Take.pc+12 ∧
      regs u 10 = regs s 10 ∧ regs u 11 = regs s 11 ∧ u.x 1 = s.x 1 ∧
      u.trace = s.trace ∧ u.reads = s.reads ∧ u.mem = s.mem ∧
      ∀ j, j < 32 → j ≠ 5 → regs u j = regs s j) := by
  let c := mailbox p σ code s
  have loaded : c.input 0 = token b := by
    rw [Context.input,show c.slot 0 = regs s 10 from UInt32.add_zero _]
    exact pending
  have h := start (c := c) pc
  have a := h.read l 5 10 0 0 (regs s 10) (Take.d0 inc) (by exact of_decide_eq_true rfl) rfl rfl
  have d := a.alu .andi 5 5 0 4 (c.input 0) 0 (Take.d1 inc) (by decide) rfl rfl
  have test := d.branch 5 0 (c.input 0 &&& 4) 0
  constructor
  · intro empty
    have clear : c.input 0 &&& 4 = 0 := by
      rw [loaded,token,ite_eq_right (by simp [empty])]
      exact (bits _ safe.pending).1
    have g := test (Take.pc+20) (Take.d2 inc) (by decide) rfl rfl (by rw [ite_eq_left clear];rfl)
    have q := g.alu .addi 10 0 0 0 0 0 (Take.d5 inc) (by decide) rfl rfl
    rw [←loaded]
    apply complete (q.finish ra (Take.d6 inc) rfl) rfl
    intro i _ a b _
    simp [put,a,b,c,mailbox]
  · intro fresh
    have mark : c.input 0 &&& 4 ≠ 0 := by rw [loaded];exact (token_rule b safe).2.mpr fresh
    obtain ⟨u,ran,pos,f,z⟩ := test (Take.pc+12) (Take.d2 inc) (by decide) rfl rfl
      (by rw [ite_eq_right mark];rfl)
    refine ⟨u,ran,pos,f 10 (by decide) _ rfl,f 11 (by decide) _ rfl,f 1 (by decide) _ rfl,
      z.trace,z.reads,?_,fun j hj ne => f j hj _ (by simp [put,ne,c,mailbox])⟩
    funext a
    by_cases near : a-c.slot 0 < 4
    · have same : load32 u.mem (c.slot 0) = load32 s.mem (c.slot 0) := z.slots 0 Nat.zero_lt_one
      have byte := Glue.octets same _ near
      rw [UInt32.add_comm,UInt32.sub_add_cancel] at byte
      exact byte
    · apply z.outside
      intro i hi
      change i < 1 at hi
      rw [show i = 0 by omega]
      exact near

theorem take_image (safe : Safe b) (fresh : b.fresh = true)
    (inc : Take.Installed code) (pc : s.pc = Take.pc) (ra : Address s)
    (l : Layout (mailbox p σ code s)) (owner : regs s 11 = b.front)
    (pending : load32 s.mem (regs s 10) = token b) :
    ∃ u, run p σ code 3 s = some u ∧ u.pc = Take.pc+12 ∧ regs u 10 = regs s 10 ∧ u.mem = s.mem ∧
    ∀ (xs : List α) (m : W → UInt8), load32 m (regs s 10) = token (posts b xs) →
      let b' := posts b xs
      Safe (taken b') ∧ (taken b').data (taken b').front = xs.getLast?.getD (b.data b.middle) ∧
      ∃ t w, Transfer p σ code {u with mem := m} t 2 w (token (taken b')) ∧
        w ≠ 0 ∧ w &&& 3 = (taken b').front ∧ t.pc = s.x 1 ∧
        ∀ j, j < 32 → caller j = false → regs t j = regs s j := by
  obtain ⟨u,ran,atPC,arg,front,link,_,_,clean,preserve⟩ := (poll_image b safe inc pc ra l pending).2 fresh
  refine ⟨u,ran,atPC,arg,clean,?_⟩
  intro xs m change
  obtain ⟨ok,same,_,f,latest⟩ := Channel.progress b safe xs
  obtain ⟨inv,tag,nonzero,idx,got⟩ := take_rule _ ok (f fresh)
  refine ⟨inv,got.trans latest,?_⟩
  let v := {u with mem := m}
  let c := mailbox p σ code v
  have ptr : regs v 10 = regs s 10 := arg
  have layout : Layout c := by
    constructor
    · intro i hi
      change i < 1 at hi
      have e : c.slot i = (mailbox p σ code s).slot i := by
        simp only [show i = 0 by omega,c,mailbox,Context.slot,ptr,show 0 < 1 by decide,ite_true]
      rw [e];exact l.normal i hi
    · intro i j hi hj ne
      change i < 1 at hi;change j < 1 at hj;omega
  have address : Address v := by change Address u;rw [Address,link];exact ra
  have load : c.input 0 = token (posts b xs) := by
    rw [Context.input,show c.slot 0 = regs v 10 from UInt32.add_zero _,ptr]
    exact change
  have a := start (c := c) (pc := Take.pc+12) atPC
  have k := a.exchange layout (regs v 11) (Take.d3 inc) rfl rfl
  obtain ⟨t,h⟩ := complete (k.finish address (Take.d4 inc) rfl) rfl
    (by intro i _ _ ne _;simp [put,ne,c,mailbox])
  have tokenOut : token (taken (posts b xs)) = regs v 11 :=
    tag.trans (same.trans (front.trans owner).symm)
  refine ⟨t,token (posts b xs),?_,nonzero,idx.symm,h.returned.trans link,?_⟩
  · rw [tokenOut,←load];exact h
  intro j hj keep
  simp [caller] at keep
  exact (h.kept j hj (by omega) (by omega) (by omega)).trans (preserve j hj (by omega))
end GlideRV.Bridge
