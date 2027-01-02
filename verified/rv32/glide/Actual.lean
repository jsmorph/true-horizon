import rv32.glide.SpanRetain
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

-- Preconditions for one UI iteration at the presence byte, with no
-- assumptions about the branch, the field, or a projected CPU state.
structure ScreenInputs (p : Platform) (σ : Nat → W) (code : Code) (lib : Geo.ROM)
    (f : Guard.FP) (e : Environment) (c : Span.Calls) (g : Guard.FP)
    (s : State) (ptr : W) (r : Bytes) : Prop where
  pc : s.pc = absentFork.pc
  geo : Geo.Loaded code
  args : Geo.Map p s
  search : Listed.Installed code
  rows : Listed.Access p s
  display : Guard.Installed code
  clamp : Clamp.Installed code
  comparison : Span.Installed code
  mapping : ∀ x a u z len, Guard.Execution p σ code lib f s x r → Reloaded false x a →
    Path p σ code a u → run p σ code len u = some z → z.pc = (gate false).vote.pc+4 →
    Span.Mapping p σ code e c g z
  commit : Commit.Installed false code
  record : Commit.Access p false (regs s 27)
  resume : Resume.Installed code
  readable : Resume.Access p (regs s 27)
  available : Guard.Layout p s
  base : regs s 18 = ptr
  count : regs s 24 = ptr+412
  prefixSafe : ∀ k : W, k.toNat < 960 → ∀ i : W, i = 900 ∨ i = 904 ∨ i = 908 →
    ¬ptr+k-(regs s 27+i) < 4
  normal : ∀ i, scratch false i → Stream.Readable p (regs s 27+UInt32.ofNat i)
  apart : ∀ i, scratch false i → ∀ k : W, k.toNat < 960 → ¬ptr+k-(regs s 27+UInt32.ofNat i) < 4
  isolated : IsolatedUI e (regs s 27) (regs s 2) ptr
  memory : ∀ x a, Guard.Execution p σ code lib f s x r →
    Reloaded false x a → SourceMemory p σ code a ptr
  packages : Alternate.Loaded code
  calls : Loaded (gate false) code
  fill : Fill.Installed code
  rank : Rank.Installed code
  chooser : Choose.Installed code
  quantizer : QuantCode code
  watch : WatchArgs.Loaded code
  program : WatchCode code

variable {lib : Geo.ROM} {f g : Guard.FP} {e : Environment} {c : Span.Calls} {post m : Bytes}
    {b : Channel.Box Bytes} {dest : Bool}

-- Every downstream obligation is about the live exit from Guard.run.
def Actual (p : Platform) (σ : Nat → W) (code : Code) (e : Environment)
    (c : Span.Calls) (g : Guard.FP) (m post : Bytes) (s x : State) : Prop :=
  let r := Work.capture post
  match Geo.selectField r s with
  | none => x.pc = 0x401039be
  | some k =>
    let score := load32 r (UInt32.ofNat k+24)
    ∃ (j : Trip p σ code) (v : Values) (a y : State) (ys : List Fill.Cell) (os : List (Option Offer))
        (u z w : State),
      Source j v post k ∧ Origin j v r k ∧ Guard.Displayed r x k ∧
      Listed.run p σ code 7 x = some a ∧ Reloaded false x a ∧
      Transit p σ code e m r a k y ys os u z w (Span.Passage p σ code e c g) ∧
      Ceiling v.seconds (regs w 11) ∧
      (¬InRange score →
        (∀ q, regs q 10 = regs w 21 →
          let c := Target.context p σ code (entered forward.watch q)
          Layout c ∧ Pool (load32 m current) c) →
        ∃ t, Path p σ code w t ∧ t.pc = rejected ∧
          load32 t.mem (regs w 21+4) = 0 ∧ load32 t.mem (regs w 21+16) = 0) ∧
      (InRange score → WatchMemory p σ code w (load32 m current) score →
        Installed code → Includes setupCode code → Includes restCode code →
        ∃ (obs : Observation p σ code) (i t : State),
          obs.current = j ∧ obs.keys = ys.map Fill.Cell.key ∧ obs.ballot = u ∧
          Path p σ code a obs.ballot ∧ run p σ code (Choose.steps obs.keys.length) obs.ballot = some z ∧
          Span.Passage p σ code e c g z w ∧ Path p σ code w t ∧ Judged obs i t)

theorem screen_image (arith : Geo.Arithmetic lib) (history : Scanned p σ code post dest)
    (flag : Work.capture post 896 ≠ 0 → dest = true)
    (held : Held m b (Work.capture post)) (stable : Kept m s)
    (cfg : ScreenInputs p σ code lib f e c g s (load32 m current) (Work.capture post)) :
    ∃ x, Guard.Execution p σ code lib f s x (Work.capture post) ∧ Actual p σ code e c g m post s x := by
  obtain ⟨cap,source,allRows⟩ := history.rows
  obtain ⟨d,checkpoint⟩ := Geo.route σ cfg.geo arith cfg.pc cfg.args
  have same := Geo.at_reader cfg.base stable held
  obtain ⟨t,path⟩ := Listed.select checkpoint cfg.search cfg.rows cfg.args same cap
  obtain ⟨x,execution⟩ := Guard.display σ f cfg.display cfg.available cap path
  refine ⟨x,execution,?_⟩
  have evidence := execution
  obtain ⟨a,entry,_,receipt⟩ := evidence
  obtain ⟨_,_,_,fixed,_,_,_⟩ := entry
  have final := fixed.join receipt.fixed
  have base := final.data.trans cfg.base
  have keep : Kept m x := by
    intro i hi
    have eq := receipt.same i hi
    rw [view,base] at eq
    exact eq.trans (held.data i hi).symm
  unfold Actual
  dsimp only
  cases yes : Geo.selectField (Work.capture post) s with
  | none => rw [yes] at receipt;exact receipt.branch
  | some k =>
    rw [yes] at receipt
    obtain ⟨pc,ptr,place,words⟩ := receipt.branch
    obtain ⟨j,v,src⟩ := source k place (fun eq => flag (Geo.only_target (by rw [←eq];exact yes)).1)
    have origin := src.origin
    obtain ⟨q,read⟩ := reload_image false x pc
    have mapped : Resume.Access p (regs x 27) := by rw [final.pane];exact cfg.readable
    have executed := (Resume.executed σ cfg.resume pc mapped).trans read.executed
    have kept := read.kept keep (by rw [final.pane];exact cfg.prefixSafe)
    have panel := read.panel.trans final.pane
    have count := read.count.trans (final.count.trans cfg.count)
    have inputs : Inputs p code q false (load32 m current) := by
      refine ⟨cfg.packages,read.pc,count,?_,?_⟩
      · rw [panel];exact cfg.normal
      · rw [panel];exact cfg.apart
    have iso : IsolatedUI e (regs q 27) (regs q 2) (load32 m current) := by
      rw [panel,read.stack,final.sp];exact cfg.isolated
    have mem := cfg.memory x q execution read
    have bound := place.bound
    have fits : (UInt32.ofNat k).toNat ≤ 920 := by rw [UInt32.toNat_ofNat'];omega
    have via : ∃ y ys os u z w, Transit p σ code e m (Work.capture post) q k y ys os u z w
        (Span.Passage p σ code e c g) := by
      apply transit_via held kept inputs cfg.calls cfg.fill cfg.rank cfg.chooser mem place
        (by rw [read.watched,ptr,base]) iso
      intro u z len path returned pc samePanel field regions n save _
      have access : Stream.Readable p (regs z 20+28) := by
        rw [field,←cfg.base,UInt32.add_assoc]
        rw [show UInt32.ofNat k+28 = UInt32.ofNat (k+28) by rw [UInt32.ofNat_add];rfl]
        apply cfg.available.fields
        · rcases place with h|⟨i,_,h⟩ <;> omega
        · omega
      obtain ⟨w,passed⟩ := Span.attached pc cfg.commit (by rw [samePanel,panel];exact cfg.record)
        cfg.comparison (cfg.mapping _ _ _ _ _ execution read path returned pc)
        access cfg.clamp cfg.quantizer
      have live := Span.retained passed regions _ fits field
      obtain ⟨n',store,record⟩ := live.record
      have eq := (Prod.mk.inj (Option.some.inj (store.symm.trans save))).2
      subst n'
      exact ⟨w,passed,live.ready,live.watch,live.panel,live.watched,live.seconds,
        live.previous,record,live.result⟩
    obtain ⟨y,ys,os,u,z,w,tr⟩ := via
    refine ⟨j,v,q,y,ys,os,u,z,w,src,origin,words,executed,read,tr,?_,?_,?_⟩
    · rw [←origin.time];exact tr.time
    · intro invalid storage
      exact (held_target (σ:=σ) held tr.source cfg.watch tr.pc cfg.program k place tr.field storage).2
        (fun ok => invalid ⟨ok.1,ok.2.1⟩)
    · intro valid watch controller setup body
      have endResult := origin.watch tr held cfg.watch cfg.program mem watch cfg.chooser
        (fun row h _ => allRows row h) controller setup body
      exact endResult.2.2 valid

end GlideRV.Bridge.Glue.Flow
