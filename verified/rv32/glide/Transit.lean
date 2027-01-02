import rv32.glide.Arrival
import rv32.glide.Update
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 4100000
set_option maxRecDepth 14000

variable {p : Platform} {σ : Nat → W} {code : Code} {s a u z w : State}
    {m r : Bytes} {b : Channel.Box Bytes} {off : Nat} {e : Environment}

def Place (r : Bytes) (off : Nat) :=
  off = 920 ∨ ∃ i : Nat, i < length r ∧ off = 416+40*i

theorem Place.bound (h : Place r off) : off ≤ 920 := by
  have cap := bounded r
  rcases h with eq|⟨i,hi,eq⟩ <;> omega

theorem apart {ptr c} (h : Pool ptr c) (i : W) (hi : i.toNat < 960) :
    ∀ j, j < c.size → ¬ ptr+i-c.slot j < 4 := by
  let k := i.toNat%4
  let n := i.toNat-k
  have v := (h n (by unfold n k;omega) (by unfold n;omega)).2 (UInt32.ofNat k)
    (by simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_ofNat',UInt32.reduceToNat];unfold k;omega)
  rw [UInt32.add_assoc,←UInt32.ofNat_add,show n+k = i.toNat by unfold n k;omega,
    UInt32.ofNat_toNat] at v
  exact v

theorem raw_seconds (held : Held m b r) (same : Kept m z) (place : Place r off)
    (ptr : regs z 20 = load32 m current+UInt32.ofNat off) :
    load32 z.mem (regs z 20+28) = load32 r (UInt32.ofNat off+28) := by
  have bound := place.bound
  have eq (i : W) (fit : i.toNat < 960) :
      z.mem (load32 m current+i) = r i := (same i fit).trans (held.data i fit)
  rw [load32,load32,ptr]
  simp only [UInt32.add_assoc]
  rw [eq _ (by simp only [UInt32.toNat_add,UInt32.toNat_ofNat',UInt32.reduceToNat];omega),
      eq _ (by simp only [UInt32.toNat_add,UInt32.toNat_ofNat',UInt32.reduceToNat];omega),
      eq _ (by simp only [UInt32.toNat_add,UInt32.toNat_ofNat',UInt32.reduceToNat];omega),
      eq _ (by simp only [UInt32.toNat_add,UInt32.toNat_ofNat',UInt32.reduceToNat];omega)]

-- A reachable chooser entry and its unique returned state. No separate
-- UI snapshot is supplied. The 52 watch bytes and result slot carry
-- through the writeback, shadow comparison and quantizer.
structure Transit (p : Platform) (σ : Nat → W) (code : Code) (e : Environment)
    (m r : Bytes) (s : State) (off : Nat) (a : State) (ys : List Fill.Cell)
    (os : List (Option Offer)) (u z w : State)
    (via : State → State → Prop := Between p σ code e) : Prop where
  built : Prepared p σ code s a false (load32 m current)
  vote : Ballot p σ code (gate false) a (fields r) ys os u
  chooser : run p σ code (Choose.steps (ys.map Fill.Cell.key).length) u = some z
  toVote : Path p σ code s u
  body : via z w
  pc : w.pc = forward.watch.pc-6
  field : regs w 20 = load32 m current+UInt32.ofNat off
  source : Kept m w
  panel : regs w 27 = regs s 27
  base : regs w 21 = regs u 10+196
  same : ∀ k : W, k.toNat < 52 → w.mem (regs w 21+k) = z.mem (regs w 21+k)
  time : Ceiling (load32 r (UInt32.ofNat off+28)) (regs w 11)
  writeback : ∃ n, applySave false z = some (start,n) ∧
    ∀ k : W, k.toNat < 8 → w.mem (regs s 27+1244+k) = n (regs s 27+1244+k)

structure SourceMemory (p : Platform) (σ : Nat → W) (code : Code) (s : State) (ptr : W)
    : Prop extends BallotMemory p σ code s false ptr where
  read : ∀ a u, Prepared p σ code s a false ptr →
    regs u 10 = regs a 10 → regs u 11 = regs a 10+248 → regs u 2 = regs a 2 →
      Pool ptr (Choose.context p σ code u)

theorem transit_via {via : State → State → Prop} (held : Held m b r) (stable : Kept m s)
    (inputs : Inputs p code s false (load32 m current))
    (win : Loaded (gate false) code) (inc : Fill.Installed code) (rank : Rank.Installed code)
    (selected : Choose.Installed code) (memory : SourceMemory p σ code s (load32 m current))
    (place : Place r off) (ptr : regs s 20 = load32 m current+UInt32.ofNat off)
    (ui : IsolatedUI e (regs s 27) (regs s 2) (load32 m current))
    (tail : ∀ u z len, Path p σ code s u → run p σ code len u = some z →
      z.pc = (gate false).vote.pc+4 → regs z 27 = regs s 27 →
      regs z 20 = load32 m current+UInt32.ofNat off →
      IsolatedUI e (regs z 27) (regs z 2) (load32 m current) →
      ∀ n, applySave false z = some (start,n) →
      (∀ x, ¬x-(regs z 27+1244) < 8 → n x = z.mem x) →
      ∃ w, Handoff p σ code e z w (load32 m current) n via) :
    ∃ a ys os u z w, Transit p σ code e m r s off a ys os u z w via := by
  obtain ⟨a,ys,os,u,built,ballot,q,z,first,ret,_⟩ :=
    held_ballot held stable false inputs win inc rank memory.build selected memory.choose
  have reg : regs z 27 = regs s 27 :=
    (ret.preserved 27 (by decide) (by decide)).trans (ballot.panel.trans built.panel)
  have sp : regs z 2 = regs s 2 := ret.stack.trans (ballot.sp.trans built.sp)
  have target : regs z 20 = load32 m current+UInt32.ofNat off :=
    (ret.preserved 20 (by decide) (by decide)).trans
      (ballot.watched.trans ((built.watched rfl).trans ptr))
  have buffer : regs u 10 = regs z 27+packet false := by
    rw [ballot.base,built.target,reg];rfl
  have keep : Kept m z := by
    intro i hi
    exact (ret.outside _ (apart (memory.read a u built ballot.base ballot.keys ballot.sp) i hi)).trans
      ((ballot.outside _ (apart (memory.build a built).2 i hi)).trans
        ((built.retained i hi).trans (stable i hi)))
  obtain ⟨n,saved,_,_,_,untouched⟩ :=
    remember_image false q ret buffer (ret.pc.trans ballot.ret)
  rw [buffer,UInt32.add_assoc] at untouched
  have isolated : IsolatedUI e (regs z 27) (regs z 2) (load32 m current) := by rw [reg,sp];exact ui
  obtain ⟨w,h⟩ := tail u z _ (built.path.join ballot.path) ret.ran (ret.pc.trans ballot.ret)
    reg target isolated n saved untouched
  refine ⟨a,ys,os,u,z,w,built,ballot,ret.ran,built.path.join ballot.path,h.trace,h.ready,
    h.watched.trans target,fun k hk => (h.result k hk).trans (keep k hk),h.panel.trans reg,?_,?_,?_,
    n,saved,?_⟩
  · rw [h.watch,buffer,UInt32.add_assoc];rfl
  · rw [h.watch];exact h.retained
  · rw [←raw_seconds held keep place target];exact h.seconds
  · rw [←reg];exact h.record

theorem transit_image (held : Held m b r) (stable : Kept m s)
    (inputs : Inputs p code s false (load32 m current))
    (win : Loaded (gate false) code) (inc : Fill.Installed code) (rank : Rank.Installed code)
    (selected : Choose.Installed code) (memory : SourceMemory p σ code s (load32 m current))
    (place : Place r off) (ptr : regs s 20 = load32 m current+UInt32.ofNat off)
    (quantizer : QuantCode code)
    (ui : IsolatedUI e (regs s 27) (regs s 2) (load32 m current)) :
    ∃ a ys os u z w, Transit p σ code e m r s off a ys os u z w := by
  apply transit_via held stable inputs win inc rank selected memory place ptr ui
  intro u z len _ _ _ _ target isolated n saved untouched
  have fits : (UInt32.ofNat off).toNat ≤ 920 := by
    have := place.bound
    rw [UInt32.toNat_ofNat'];omega
  exact handoff p σ quantizer e z _ _ fits target isolated n saved untouched
end GlideRV.Bridge.Glue.Flow
