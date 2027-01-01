import rv32.glide.History
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {e : Environment}
    {post m : Bytes} {b : Channel.Box Bytes} {dest : Bool} {d : State}

-- Start at the empty count. The address is the actual back slot at
-- publication. No count limit, result byte or score assumption at post.
def Scanned (p : Platform) (σ : Nat → W) (code : Code) (post : Bytes) (dest : Bool) :=
  let base := slot (load32 post array) (load32 post back)
  ∃ start, (load32 start (base+412)).toNat = 0 ∧ History p σ code base post start 0 dest

theorem Scanned.rows (h : Scanned p σ code post dest) :
    (sizeWord (Work.capture post)).toNat ≤ 12 ∧
    (∀ k, Place (Work.capture post) k → (k = 920 → dest = true) → Sampled p σ code post k) ∧
    (∀ x ∈ fields (Work.capture post), ∃ j : Trip p σ code, Carries j.score x.score) := by
  obtain ⟨start,empty,steps⟩ := h
  obtain ⟨k,later⟩ := steps.copies
  obtain ⟨_,lim,eq,_⟩ := later.retain (by decide) empty
  obtain ⟨rows,last⟩ := steps.sources rfl empty (by decide)
  refine ⟨by rw [sizeWord,Work.captured,eq];exact lim,?_,?_⟩
  · rintro k (rfl | ⟨i,hi,rfl⟩) supplied
    · exact last (supplied rfl)
    · exact rows i (Nat.zero_le _) hi
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,v,src⟩ := rows i (Nat.zero_le _) (List.mem_range.mp hi)
    have word := src.origin.score
    have align : UInt32.ofNat (416+40*i)+24 = 412+UInt32.ofNat (40*i)+28 := by
      rw [UInt32.ofNat_add 416 (40*i),UInt32.add_comm (UInt32.ofNat 416),
        UInt32.add_comm (412:W),UInt32.add_assoc,UInt32.add_assoc]
      rfl
    rw [align] at word
    exact ⟨j,fun _ someScore => Option.some.inj (someScore.symm.trans word)⟩

-- Unlike the general UI contract, the numerical origins are conclusions.
-- If a destination was not sampled, only a listed selection is covered.
def Decision (p : Platform) (σ : Nat → W) (code : Code) (e : Environment)
    (m post : Bytes) (d : State) : Prop :=
  let r := Work.capture post
  match judgedField r (half (panelAt d) 896) (direction d) with
  | none => display d = some {d with mem := flag d 0,pc := 0x401039be}
  | some k =>
    let score := load32 r (UInt32.ofNat k+24)
    ∃ (j : Trip p σ code) (v : Values) (x s a : State) (ys : List Fill.Cell) (os : List (Option Offer))
        (u z w : State),
      Source j v post k ∧ Origin j v r k ∧ Seen d x k ∧ Reloaded false x s ∧
      Transit p σ code e m r s k a ys os u z w ∧ Ceiling v.seconds (regs w 11) ∧
      (¬InRange score →
        (∀ y, regs y 10 = regs w 21 →
          let c := Target.context p σ code (entered forward.watch y)
          Layout c ∧ Pool (load32 m current) c) →
        ∃ t, Path p σ code w t ∧ t.pc = rejected ∧
          load32 t.mem (regs w 21+4) = 0 ∧ load32 t.mem (regs w 21+16) = 0) ∧
      (InRange score → WatchMemory p σ code w (load32 m current) score →
        Installed code → Includes setupCode code → Includes restCode code →
        ∃ (obs : Observation p σ code) (i t : State),
          obs.current = j ∧ obs.keys = ys.map Fill.Cell.key ∧ obs.ballot = u ∧
          Path p σ code s obs.ballot ∧ run p σ code (Choose.steps obs.keys.length) obs.ballot = some z ∧
          Between p σ code e z w ∧ Path p σ code w t ∧ Judged obs i t)

def Present (post : Bytes) (d : State) (dest : Bool) :=
  judgedField (Work.capture post) (half (panelAt d) 896) (direction d) = some 920 → dest = true

theorem decision_image (history : Scanned p σ code post dest)
    (held : Held m b (Work.capture post)) (stable : Kept m d)
    (ui : UI p σ code e d (load32 m current)) (selected : Present post d dest) :
    Decision p σ code e m post d := by
  obtain ⟨cap,source,allRows⟩ := history.rows
  have judged := ui_image held stable cap ui
  unfold Decision
  dsimp only
  cases h : judgedField (Work.capture post) (half (panelAt d) 896) (direction d) with
  | none => rw [h] at judged;exact judged
  | some k =>
    rw [h] at judged
    obtain ⟨loc,x,s,a,ys,os,u,z,w,seen,read,tr,bad,ok⟩ := judged
    obtain ⟨j,v,src⟩ := source k loc (fun eq => selected (by rw [←eq];exact h))
    have origin := src.origin
    refine ⟨j,v,x,s,a,ys,os,u,z,w,src,origin,seen,read,tr,?_,bad,?_⟩
    · rw [←origin.time];exact tr.time
    · intro valid watch controller setup body
      exact (ok valid watch j v origin (fun x hx _ => allRows x hx) controller setup body).2
end GlideRV.Bridge.Glue.Flow
