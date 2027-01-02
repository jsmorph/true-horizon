import rv32.glide.Append
import rv32.glide.Cycle
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 2700000
set_option maxRecDepth 14000

variable {p : Platform} {σ : Nat → W} {code : Code}
    {s t a u z w : State} {f : Bool} {m r : Bytes} {off : Nat}
    {j : Trip p σ code} {v : Values} {e : Environment}
    {ys : List Fill.Cell} {os : List (Option Offer)}

-- For listed rows the later linked copies may change both count and
-- payload. For the last destination there are no later modeled copies.
def Sweep (p : Platform) (σ : Nat → W) (code : Code) (s t : State) (f : Bool) (post : Bytes) :=
  slot (load32 post array) (load32 post back) = regs s 8 ∧
  if f then ∃ n, Work.Later p σ code (regs s 8) t.mem ((Work.count s).toNat+1) post n
  else ∀ i, i < 10 → load32 post (Work.dst s f i) = load32 t.mem (Work.dst s f i)

structure Origin (j : Trip p σ code) (v : Values) (r : Bytes) (off : Nat) : Prop where
  place : Place r off
  score : j.score = some (load32 r (UInt32.ofNat off+24))
  time : load32 r (UInt32.ofNat off+28) = v.seconds

theorem at_offset (layout : Work.Ranges p s f) (owner : slot (load32 m array) (load32 m back) = regs s 8)
    (i : Nat) (hi : i < 10) :
    load32 (Work.capture m) (UInt32.ofNat (Work.offset s f)+UInt32.ofNat (4*i)) =
      load32 m (Work.dst s f i) := by
  rw [Work.captured,owner]
  have room := layout.room
  have bounds := Work.bounds layout
  congr 1
  apply UInt32.toNat_inj.mp
  rw [Work.position layout i hi]
  simp only [UInt32.toNat_add,UInt32.toNat_ofNat']
  omega

theorem origin_image {route : Profile} (der : Derived j route) (layout : Work.Ranges p s f)
    (copy : Work.Stored p σ code s t f (copyEnd f))
    (score : load32 t.mem (Work.dst s f 6) = route.out.1)
    (time : load32 t.mem (Work.dst s f 7) = v.seconds) :
    ∀ post, Sweep p σ code s t f post → Origin j v (Work.capture post) (Work.offset s f) := by
  intro post sweep
  obtain ⟨owner,after⟩ := sweep
  have kept : Work.Remains s t f post ∧ Place (Work.capture post) (Work.offset s f) := by
    cases f with
    | false => exact ⟨⟨owner,after⟩,.inl rfl⟩
    | true =>
      obtain ⟨k,tail⟩ := (show ∃ n, Work.Later p σ code (regs s 8) t.mem
        ((Work.count s).toNat+1) post n from after)
      obtain ⟨keep,len,lt,_⟩ := Work.posted layout copy tail owner
      exact ⟨keep,.inr ⟨_,by rw [len];exact lt,rfl⟩⟩
  refine ⟨kept.2,?_,?_⟩
  · have exactScore := (at_offset layout owner 6 (by decide)).trans
      ((kept.1.same 6 (by decide)).trans score)
    exact der.result.trans (congrArg some exactScore.symm)
  · exact (at_offset layout owner 7 (by decide)).trans ((kept.1.same 7 (by decide)).trans time)

theorem produced (j : Trip p σ code) (f : Bool) (dest : W) (rom : Bytes)
    (v : Values) (rest : State) (h : Caller j f dest rom v rest) :
    ∃ (route : Profile) (a u : State) (m : Bytes) (s t : State), Derived j route ∧
      a.pc = site_1074810302.pc ∧ step p σ code a = some j.terrain ∧
      run p σ code (Field.steps j.heights.length) j.terrain = some u ∧
      Score.project u rom = some (0x40104bce,m) ∧
      execute (regs j.terrain 2) (regs j.terrain 9) m v rest = some s ∧
      regs s 8 = dest ∧ Work.Stored p σ code s t f (copyEnd f) ∧
      ∀ post, Sweep p σ code s t f post → Origin j v (Work.capture post) (Work.offset s f) := by
  obtain ⟨route,a,u,m,s,t,der,pc,step,ran,write,backToCopy,base,layout,copy,score,time,_⟩ :=
    through_copy j f dest rom v rest h
  refine ⟨route,a,u,m,s,t,der,pc,step,ran,write,backToCopy,base,copy,?_⟩
  exact origin_image der layout copy score time

-- Same payload, index, time and score as the post. No input assertion
-- equating a separate watch score with the return from the route.
theorem Origin.watch (h : Origin j v r off)
    {via : State → State → Prop} (tr : Transit p σ code e m r s off a ys os u z w via)
    {b : Channel.Box Bytes} (held : Held m b r)
    (args : WatchArgs.Loaded code) (program : WatchCode code)
    (memory : SourceMemory p σ code s (load32 m current))
    (watch : WatchMemory p σ code w (load32 m current) (load32 r (UInt32.ofNat off+24)))
    (selected : Choose.Installed code)
    (sources : ∀ x ∈ fields r, Fill.Allowed (regs s 12) x →
      ∃ other : Trip p σ code, Carries other.score x.score)
    (controller : Installed code) (setup : Includes setupCode code) (body : Includes restCode code) :
    Ceiling v.seconds (regs w 11) ∧
    (¬InRange (load32 r (UInt32.ofNat off+24)) → ∃ t, Path p σ code w t ∧ t.pc = rejected ∧
      load32 t.mem (regs w 21+4) = 0 ∧ load32 t.mem (regs w 21+16) = 0) ∧
    (InRange (load32 r (UInt32.ofNat off+24)) → ∃ (obs : Observation p σ code) (i t : State),
      obs.current = j ∧ obs.keys = ys.map Fill.Cell.key ∧ obs.ballot = u ∧
      Path p σ code s obs.ballot ∧ run p σ code (Choose.steps obs.keys.length) obs.ballot = some z ∧
      via z w ∧ Path p σ code w t ∧ Judged obs i t) := by
  refine ⟨by rw [←h.time];exact tr.time,tr.reject held h.place args program watch,?_⟩
  intro ok
  exact tr.judged held h.place args program watch ok selected memory j
    (fun _ eq => Option.some.inj (eq.symm.trans h.score)) sources controller setup body
end GlideRV.Bridge.Glue.Flow
