import rv32.glide.Reload
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 420000
set_option maxRecDepth 12000

variable {p : Platform} {σ : Nat → W} {code : Code} {d s a u z w : State}
    {m r : Bytes} {b : Channel.Box Bytes} {off : Nat} {e : Environment}
    {ys : List Fill.Cell} {os : List (Option Offer)} {f : Bool} {ptr : W}

def OutsideWord (addr : W) (c : Context) :=
  ∀ k : W, k < 4 → ∀ i, i < c.size → ¬addr+k-c.slot i < 4

-- Separations only, not equalities between values at different times.
structure TimerSpace (p : Platform) (σ : Nat → W) (code : Code) (s a u : State)
    (f : Bool) : Prop where
  rows : OutsideWord (regs s 27+record f+4) (Fill.context p σ code (entered (gate f).post a))
  chooser : OutsideWord (regs s 27+record f+4) (Choose.context p σ code u)

theorem Reloaded.kept (h : Reloaded f d s) (stable : Kept m d)
    (sep : ∀ k : W, k.toNat < 960 → ∀ i : W, i = 900 ∨ i = 904 ∨ i = 908 →
      ¬load32 m current+k-(regs d 27+i) < 4) : Kept m s :=
  fun k hk => (h.outside _ (sep k hk)).trans (stable k hk)

theorem initial_image (h : Reloaded f d s) (built : Prepared p σ code s a f ptr)
    (vote : Ballot p σ code (gate f) a (fields r) ys os u) :
    let i := (Choose.context p σ code u).input
    let addr := regs d 27+record f
    i 1 = Fill.settled (half d.mem addr) 0 0 ys ∧
    i 2 = Fill.settled (half d.mem (addr+2)) 0 0 ys ∧
    i 3 = load32 d.mem (addr+4) ∧ i 4 = regs d 9 ∧
    regs a 12 = (if f then 65535 else half d.mem (regs d 27+896)) := by
  have link := vote.timers
  dsimp only at link ⊢
  rw [built.incumbent,built.rival,built.since,built.now,h.incumbent,h.challenger,h.since,h.clock] at link
  refine ⟨link.1,link.2.1,link.2.2.1,link.2.2.2,?_⟩
  rw [built.except]
  cases f
  · exact h.except rfl
  · rfl

private theorem afterScratch (a k : W) (hk : k < 4) (i : Nat) (hi : scratch f i) :
    ¬a+record f+4+k-(a+UInt32.ofNat i) < 4 := by
  simp only [UInt32.add_assoc,delta]
  cases f <;> simp only [scratch,record,packet,Bool.false_eq_true,↓reduceIte,
    UInt32.lt_iff_toNat_lt,UInt32.toNat_add,UInt32.toNat_sub,UInt32.toNat_ofNat',UInt32.reduceToNat] at hi hk ⊢ <;> omega

private theorem afterPrefix (a k : W) (hk : k < 4) (i : W)
    (hi : i = 900 ∨ i = 904 ∨ i = 908) : ¬a+record f+4+k-(a+i) < 4 := by
  simp only [UInt32.add_assoc,delta]
  rcases hi with rfl|rfl|rfl <;> cases f <;>
    simp only [record,packet,Bool.false_eq_true,↓reduceIte,UInt32.lt_iff_toNat_lt,
      UInt32.toNat_add,UInt32.toNat_sub,UInt32.reduceToNat] at hk ⊢ <;> omega

theorem prior_time (h : Reloaded f d s) (built : Prepared p σ code s a f ptr)
    (vote : Ballot p σ code (gate f) a (fields r) ys os u)
    (separate : TimerSpace p σ code s a u f)
    (q : Choose.Record (Choose.context p σ code u).input (ys.map Fill.Cell.key))
    (ret : Choose.Returned (Choose.context p σ code u) (Choose.steps (ys.map Fill.Cell.key).length) q z) :
    load32 z.mem (regs s 27+record f+4) = load32 d.mem (regs d 27+record f+4) := by
  have byte (k : W) (hk : k < 4) :
      z.mem (regs s 27+record f+4+k) = d.mem (regs d 27+record f+4+k) := by
    refine (ret.outside (regs s 27+record f+4+k) (separate.chooser k hk)).trans
      ((vote.outside (regs s 27+record f+4+k) (separate.rows k hk)).trans
       ((built.outside (regs s 27+record f+4+k) (afterScratch (f:=f) (regs s 27) k hk)).trans ?_))
    rw [h.panel]
    exact h.outside (regs d 27+record f+4+k) (afterPrefix (f:=f) (regs d 27) k hk)
  have first := byte 0 (by decide)
  simp only [UInt32.add_zero] at first
  rw [load32,load32,first,byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

-- The old time on the non-reset path is the original pre-call word,
-- even if arithmetic on the clock will wrap. The incumbent and rival
-- are the ones recorded by this exact decision at the end of Transit.
theorem Transit.cycle {via : State → State → Prop} (t : Transit p σ code e m r s off a ys os u z w via)
    (h : Reloaded false d s) (separate : TimerSpace p σ code s a u false)
    (selected : Choose.Installed code) (memory : SourceMemory p σ code s (load32 m current)) :
    let i := (Choose.context p σ code u).input
    let addr := regs d 27+1244
    ∃ q : Choose.Record i (ys.map Fill.Cell.key), Choose.Decision i q os ∧
      half w.mem addr = i (18+q.vote.1.toNat) &&& 65535 ∧
      half w.mem (addr+2) = (if q.vote.2 = 0 then 65535 else i (18+q.top.1.toNat) &&& 65535) ∧
      load32 w.mem (addr+4) = (if q.vote.2 = 2 then regs d 9 else load32 d.mem (addr+4)) := by
  obtain ⟨q,decision,id,rival,time⟩ := t.saved selected memory
  obtain ⟨x,v,_,ret,_⟩ := t.vote.decision selected
    (memory.choose a u t.built t.vote.base t.vote.keys t.vote.sp).1
  have eq : run p σ code (Choose.steps (ys.map Fill.Cell.key).length) u = some v := ret.ran
  rw [t.chooser] at eq
  cases Option.some.inj eq
  have old : load32 z.mem (regs s 27+1244+4) = load32 d.mem (regs d 27+1244+4) :=
    prior_time (f:=false) h t.built t.vote separate x ret
  rw [old,h.clock] at time
  rw [h.panel] at time id rival
  exact ⟨q,decision,id,rival,time⟩

-- The primary path uses its own panel object and has no watch call
-- here. Carry the result slot and the actual post-command timestamp
-- through the end of this path as well.
set_option maxHeartbeats 1500000 in
theorem primary_image (held : Held m b r) (stable : Kept m d)
    (pc : d.pc = readPC true) (ptr : regs d 18 = load32 m current)
    (loaded : Primary.Loaded code) (win : Loaded (gate true) code)
    (inc : Fill.Installed code) (rank : Rank.Installed code) (selected : Choose.Installed code)
    (normal : Stream.Readable p (regs d 27+1424))
    (disjoint : ∀ k : W, k.toNat < 960 →
      ¬load32 m current+k-(regs d 27+1424) < 4 ∧ ¬load32 m current+k-(regs d 27+340) < 8)
    (memory : ∀ s, Reloaded true d s → BallotMemory p σ code s true (load32 m current))
    (space : ∀ s a ys os u, Reloaded true d s → Prepared p σ code s a true (load32 m current) →
      Ballot p σ code (gate true) a (fields r) ys os u →
      TimerSpace p σ code s a u true ∧ Pool (load32 m current) (Choose.context p σ code u)) :
    ∃ (s a : State) (ys : List Fill.Cell) (os : List (Option Offer)) (u z : State) (n : Bytes), Reloaded true d s ∧ Prepared p σ code s a true (load32 m current) ∧
      Ballot p σ code (gate true) a (fields r) ys os u ∧ Path p σ code s z ∧
      applySave true z = some (stopPC true,n) ∧
      (∀ k : W, k.toNat < 960 → n (load32 m current+k) = m (load32 m current+k)) ∧
      let i := (Choose.context p σ code u).input
      let addr := regs d 27+340
      ∃ q : Choose.Record i (ys.map Fill.Cell.key), Choose.Decision i q os ∧
        half n addr = i (18+q.vote.1.toNat) &&& 65535 ∧
        half n (addr+2) = (if q.vote.2 = 0 then 65535 else i (18+q.top.1.toNat) &&& 65535) ∧
        load32 n (addr+4) = (if q.vote.2 = 2 then regs d 9 else load32 d.mem (addr+4)) := by
  obtain ⟨s,h⟩ := reload_image true d pc
  have keep : Kept m s := by
    intro k hk
    simp only [h.memory,ite_true]
    exact stable k hk
  have input : Inputs p code s true (load32 m current) := by
    refine ⟨loaded,h.pc,h.source.trans ptr,?_,?_⟩
    · intro i hi
      change i = 1424 at hi
      rw [hi,h.panel];exact normal
    · intro i hi k hk
      change i = 1424 at hi
      rw [hi,h.panel];exact (disjoint k hk).1
  have mem := memory s h
  obtain ⟨a,ys,os,u,built,vote,q,z,path,ret,decision⟩ :=
    held_ballot held keep true input win inc rank mem.build selected mem.choose
  obtain ⟨sep,pool⟩ := space s a ys os u h built vote
  have reg : regs z 27 = regs s 27 :=
    (ret.preserved 27 (by decide) (by decide)).trans (vote.panel.trans built.panel)
  have clock : regs z 9 = regs d 9 :=
    (ret.preserved 9 (by decide) (by decide)).trans (vote.clock.trans (built.clock.trans h.clock))
  have buffer : regs u 10 = regs z 27+packet true := by
    rw [vote.base,built.target,reg];rfl
  obtain ⟨n,save,id,other,time,out⟩ := remember_image true q ret buffer (ret.pc.trans vote.ret)
  have addr : regs u 10+296 = regs d 27+340 := by rw [buffer,reg,h.panel,UInt32.add_assoc];rfl
  have prev := prior_time h built vote sep q ret
  rw [show record true = 340 by rfl,h.panel] at prev
  simp only [addr,clock,prev] at id other time out
  refine ⟨s,a,ys,os,u,z,n,h,built,vote,path,save,?_,q,decision,id,other,time⟩
  intro i hi
  exact (out _ (disjoint i hi).2).trans
    ((ret.outside _ (apart pool i hi)).trans
     ((vote.outside _ (apart (mem.build a built).2 i hi)).trans
       ((built.retained i hi).trans (keep i hi))))
end GlideRV.Bridge.Glue.Flow
