import rv32.glide.GeoSelect
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

-- Installation, mapping and separation at the start of the byte load.
-- The only state-dependent continuation obligation is address safety at
-- the reload. The checkpoint and its sign, PC and selected row are outputs.
structure Config (p : Platform) (σ : Nat → W) (code : Code) (lib : ROM) (e : Environment)
    (s : State) (ptr : W) : Prop where
  pc : s.pc = absentFork.pc
  geo : Loaded code
  map : Map p s
  base : regs s 18 = ptr
  count : regs s 24 = ptr+412
  safe : ∀ k : W, k.toNat < 960 → ∀ i : W, i = 898 ∨ i = 900 ∨ i = 904 ∨ i = 908 →
    ¬ptr+k-(regs s 27+i) < 4
  normal : ∀ i, scratch false i → Stream.Readable p (regs s 27+UInt32.ofNat i)
  apart : ∀ i, scratch false i → ∀ k : W, k.toNat < 960 → ¬ptr+k-(regs s 27+UInt32.ofNat i) < 4
  isolated : IsolatedUI e (regs s 27) (regs s 2) ptr
  memory : ∀ d k u a, Steps p σ code lib s d (prefixSteps s) →
    Seen d u k → Reloaded false u a → SourceMemory p σ code a ptr
  packages : Alternate.Loaded code
  calls : GlideRV.Bridge.Glue.Loaded (gate false) code
  fill : Fill.Installed code
  rank : Rank.Installed code
  chooser : Choose.Installed code
  quantizer : QuantCode code
  args : WatchArgs.Loaded code
  program : WatchCode code

variable {e : Environment} {d : State} {ptr : W} {post m : Bytes}
    {b : Channel.Box Bytes} {dest : Bool}

theorem Config.advance (cfg : Config p σ code lib e s ptr)
    (q : Checkpoint p σ code lib s d) : UI p σ code e d ptr := by
  have f := q.fixed
  refine ⟨q.entry,f.data.trans cfg.base,f.count.trans cfg.count,?_,?_,?_,?_,
    fun k u a => cfg.memory d k u a q.run,cfg.packages,cfg.calls,cfg.fill,cfg.rank,cfg.chooser,
    cfg.quantizer,cfg.args,cfg.program⟩
  · rw [f.pane];exact cfg.safe
  · rw [f.pane];exact cfg.normal
  · rw [f.pane];exact cfg.apart
  · rw [f.pane,f.sp];exact cfg.isolated

structure Result (p : Platform) (σ : Nat → W) (code : Code) (lib : ROM)
    (e : Environment) (m post : Bytes) (s d : State) : Prop where
  route : Checkpoint p σ code lib s d
  same : SameResult (view s) (Work.capture post)
  selected : choice d = selectField (Work.capture post) s
  index : judgedField (Work.capture post) (half (panelAt d) 896) (direction d) =
    selectField (Work.capture post) s
  decision : Decision p σ code e m post d

theorem decision (arith : Arithmetic lib) (history : Scanned p σ code post dest)
    (flag : Work.capture post 896 ≠ 0 → dest = true)
    (held : Held m b (Work.capture post)) (stable : Kept m s)
    (cfg : Config p σ code lib e s (load32 m current)) :
    ∃ d, Result p σ code lib e m post s d := by
  obtain ⟨d,q⟩ := route σ cfg.geo arith cfg.pc cfg.map
  have same := at_reader cfg.base stable held
  have sel := q.selection cfg.map same
  have ui := cfg.advance q
  have keep := retained cfg.map cfg.base stable q
  have eq := (choice_image held keep ui.base history.rows.1).1.trans sel
  refine ⟨d,q,same,eq,sel,decision_image history held keep ui ?_⟩
  intro yes
  exact flag (only_target (sel.symm.trans yes)).1

-- One acquired version, including both coordinates and the presence byte.
-- The environment may publish any finite number of subsequent jobs.
theorem update {base : W} {worker : Bool} (σ : Nat → W) (arith : Arithmetic lib)
    (reader : Consumer p code) (region : Region base) (ok : Channel.Safe b)
    (w : Producer p code s worker) (control : Control s.mem b base)
    (index : regs s 11 = load32 s.mem back) (history : Scanned p σ code s.mem dest)
    (flag : Work.capture s.mem 896 ≠ 0 → dest = true)
    (r : State) (pc : r.pc = Reader.site.pc-8) (global : regs r 3 = gp) :
    ∃ t v, Path p σ code s t ∧ t.pc = (postSite worker).pc + (if worker then 16 else 8) ∧
      Path p σ code {r with mem := t.mem} v ∧ v.pc = Reader.site.pc+42 ∧
      Held v.mem (Channel.taken (Channel.sent b (Work.capture s.mem))) (Work.capture s.mem) ∧
      (sizeWord (Work.capture s.mem)).toNat ≤ 12 ∧
      ∀ js : List Job, (∀ j ∈ js, Producer p code j.atCall j.worker) →
        ∃ n, Writes p σ code v.mem js n ∧
          ∀ (a : State) (env : Environment),
            (∀ i : W, i.toNat < 960 → a.mem (load32 v.mem current+i) = n (load32 v.mem current+i)) →
            Config p σ code lib env a (load32 v.mem current) →
            ∃ d, Result p σ code lib env v.mem s.mem a d := by
  obtain ⟨t,v,pub,stop,take,done,held,later⟩ :=
    Work.at_post σ reader region ok w control index r pc global
  refine ⟨t,v,pub,stop,take,done,held,history.rows.1,?_⟩
  intro js inputs
  obtain ⟨n,writes,stable⟩ := later js inputs
  refine ⟨n,writes,?_⟩
  intro a env unchanged cfg
  exact decision arith history flag held (fun i hi => (unchanged i hi).trans (stable a i hi)) cfg

end GlideRV.Bridge.Glue.Flow.Geo
