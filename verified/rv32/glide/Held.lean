import rv32.glide.Prepare
import rv32.glide.Joined
open P4
namespace GlideRV.Bridge.Glue
set_option maxHeartbeats 2100000
set_option maxRecDepth 8500

variable {p : Platform} {σ : Nat → W} {code : Code} {s : State}
    {m : Bytes} {b : Channel.Box Bytes} {r : Bytes}

-- Address-only conditions for the held pool. The data in the slot are
-- supplied by exchange_image and protected through the setup stores.
def Pool (base : W) (c : Context) :=
  ∀ i : Nat, i % 4 = 0 → i+4 ≤ 960 →
    let a := base + UInt32.ofNat i
    Stream.Readable c.p a ∧ ∀ k : W, k < 4 → ∀ j, j < c.size → ¬a+k-c.slot j < 4

def Kept (m : Bytes) (s : State) :=
  ∀ i : W, i.toNat < 960 → s.mem (load32 m current+i) = m (load32 m current+i)

theorem held_ballot (held : Held m b r) (stable : Kept m s) (f : Bool)
    (inputs : Inputs p code s f (load32 m current))
    (win : Loaded (gate f) code) (inc : Fill.Installed code) (rank : Rank.Installed code)
    (memory : ∀ a, Prepared p σ code s a f (load32 m current) →
      let c := Fill.context p σ code (entered (gate f).post a)
      Layout c ∧ Pool (load32 m current) c)
    (selected : Choose.Installed code)
    (table : ∀ a u, Prepared p σ code s a f (load32 m current) →
        regs u 10 = regs a 10 → regs u 11 = regs a 10+248 → regs u 2 = regs a 2 →
        Layout (Choose.context p σ code u) ∧ Fill.Clearance (Choose.context p σ code u)) :
    ∃ a ys os u, Prepared p σ code s a f (load32 m current) ∧
      Ballot p σ code (gate f) a (fields r) ys os u ∧
      ∃ (q : Choose.Record (Choose.context p σ code u).input (ys.map Fill.Cell.key)) (t : State),
        Path p σ code s t ∧ Choose.Returned (Choose.context p σ code u)
          (Choose.steps (ys.map Fill.Cell.key).length) q t ∧
        Choose.Decision (Choose.context p σ code u).input q os := by
  obtain ⟨a,args⟩ := prepare_image σ inputs
  obtain ⟨layout,pool⟩ := memory a args
  have packet := held.packet (c:=Fill.context p σ code (entered (gate f).post a))
    ⟨fun i hi => (args.retained i hi).trans (stable i hi),pool⟩ args.source
  obtain ⟨ys,os,u,ballot⟩ := ballot_image p σ code a f win inc rank args.atPC args.base args.member
    layout _ _ packet (fun v x y z => (table a v args x y z).2)
  obtain ⟨q,t,path,done,decision⟩ := ballot.decision selected
    (table a u args ballot.base ballot.keys ballot.sp).1
  exact ⟨a,ys,os,u,args,ballot,q,t,args.path.join path,done,decision⟩

-- Input is the address of either a listed field or the extra destination.
-- Fetch its score from the very same held bytes. No validity flag is given.
theorem held_target (held : Held m b r) (stable : Kept m s)
    (win : WatchArgs.Loaded code) (pc : s.pc = forward.watch.pc-6)
    (program : WatchCode code)
    (off : Nat) (location : off = 920 ∨ ∃ i : Nat, i < length r ∧ off = 416+40*i)
    (ptr : regs s 20 = load32 m current + UInt32.ofNat off)
    (memory : ∀ a, regs a 10 = regs s 21 →
        let c := Target.context p σ code (entered forward.watch a)
        Layout c ∧ Pool (load32 m current) c) :
    let score := load32 r (UInt32.ofNat off+24)
    (Target.valid score (regs s 11) → ∃ a v, a.mem = s.mem ∧ regs a 10 = regs s 21 ∧ Path p σ code s a ∧
      Delivered p σ code a v score ∧ Path p σ code s v ∧ (context p σ code v).input 4 = regs s 11) ∧
    (¬Target.valid score (regs s 11) → ∃ v, Path p σ code s v ∧ v.pc = rejected ∧
      load32 v.mem (regs s 21+4) = 0 ∧ load32 v.mem (regs s 21+16) = 0) := by
  obtain ⟨a,start,pos,mem,watch,base,field,sec⟩ := watch_args p σ code s win pc
  obtain ⟨layout,pool⟩ := memory a watch
  have snap := held.snapshot (c:=Target.context p σ code (entered forward.watch a))
    ⟨fun i hi => (congrFun mem _).trans (stable i hi),pool⟩
  have src := snap.watched off location (field.trans ptr)
  constructor
  · intro ok
    obtain ⟨v,d⟩ := target_gate p σ code a program pos base layout _ src (by rw [sec];exact ok)
    exact ⟨a,v,mem,watch,start,d,start.join d.path,d.seconds.trans sec⟩
  · intro bad
    obtain ⟨v,path,exit,_,lo,hi⟩ := failed program pos layout _ src (by rw [sec];exact bad)
    rw [watch] at lo hi
    exact ⟨v,start.join path,exit,lo,hi⟩
end GlideRV.Bridge.Glue
