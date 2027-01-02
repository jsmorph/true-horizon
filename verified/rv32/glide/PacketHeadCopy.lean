import rv32.glide.PacketHeadEnd
open P4
namespace GlideRV.Bridge.Glue.Flow.PacketHead
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

variable {p : Platform} {σ : Nat → W} {code : Code} {m : M}

theorem domain_eq {a b : Regs} (h : ∀ i, i < 11 → b i = a i) (d : Aircraft.Domain a) :
    Aircraft.Domain b := by
  constructor
  · intro j hj; rw [h j (by omega)]; exact d.finite j hj
  all_goals first
    | (rw [h 0 (by decide)]; exact d.north)
    | (rw [h 1 (by decide)]; exact d.east)
    | (rw [h 2 (by decide)]; exact d.cos)
    | (rw [h 3 (by decide)]; exact d.sin)
    | (rw [h 4 (by decide)]; exact d.tas)
    | (rw [h 5 (by decide)]; exact d.ratio)
    | (rw [h 4 (by decide)]; exact d.speed)
    | (rw [h 8 (by decide)]; exact d.turn)
    | (rw [h 6 (by decide)]; exact d.height)
    | (rw [h 7 (by decide)]; exact d.reserve)
    | (rw [h 9 (by decide),h 4 (by decide)]; exact d.initial)
    | (rw [h 10 (by decide)]; exact d.full)

-- Two genuine execution gaps remain at the linked libm routines. This
-- theorem records both contracts and connects each actual caller state,
-- the controller entry and return, and the worker copy. The library
-- results are still arguments, not verified trigonometric approximations.
theorem head_to_copy (cos sin : W) (listed : Bool) (dest : W)
    (frame : PacketTail.Frame m listed dest) (headCode : Installed code)
    (pc : m.cpu.pc = entry)
    (n : Span.normal p (m.cpu.x 8) 4 = true)
    (east : Span.normal p (m.cpu.x 8+4) 4 = true)
    (co : Span.normal p (m.cpu.x 8+8) 4 = true)
    (cosine : ∀ a, Entered m a cosPC cosReturn firstMemory →
      ∃ b, TrigReturned a b cosReturn cos)
    (sine : ∀ b c, Entered b c sinPC PacketTail.entry secondMemory →
      c.fp.reg 10 = m.fp.reg 9 → ∃ t, TrigReturned c t PacketTail.entry sin)
    (tailCode : PacketTail.Installed code)
    (tailAccess : ∀ t, t.cpu.pc = PacketTail.entry → PacketTail.Frame t listed dest → PacketTail.Mapped p t)
    (flightCode : Aircraft.Installed code) (pathCode : PathReturn.Installed code)
    (timeCode : WorkerTime.Installed code) (returnCode : WorkerReturn.Installed code)
    (copyCode : if listed then Work.Listed.Loaded code else Work.Destination.Loaded code)
    (domain : Aircraft.Domain (expected m cos sin))
    (layout : ∀ a t, PacketTail.Entered a t → Layout (Aircraft.context p σ code t.cpu))
    (pathMapped : ∀ a t, PacketTail.Entered a t → PathReturn.Mapped p t)
    (map7 : Span.normal p (m.cpu.x 2+16) 4 = true)
    (map8 : Span.normal p (m.cpu.x 2+12) 4 = true)
    (timeAccess : ∀ t, t.cpu.pc = WorkerTime.entry → t.cpu.x 2 = m.cpu.x 2+80 →
      t.cpu.x 8 = load32 m.cpu.mem (m.cpu.x 2+72) →
      WorkerTime.Access p t.cpu ∧ WorkerReturn.Mapped p t)
    (copyRanges : ∀ t q, WorkerReturn.Frame t listed dest → WorkerReturn.Returned t q →
      Work.Ranges p q.cpu listed) :
    ∃ (a b c t v : M) (r : Aircraft.Record (Aircraft.context p σ code v.cpu).input)
      (u : State) (j q : M) (out : State),
      run p code 5 m = some a ∧ Entered m a cosPC cosReturn firstMemory ∧
      TrigReturned a b cosReturn cos ∧ run p code 5 b = some c ∧ Entered b c sinPC PacketTail.entry secondMemory ∧
      TrigReturned c t PacketTail.entry sin ∧
      PacketTail.run p code 12 t = some v ∧ PacketTail.Entered t v ∧
      (∀ i, i < 11 → (Aircraft.context p σ code v.cpu).input i = expected m cos sin i) ∧
      Aircraft.Returned (Aircraft.context p σ code v.cpu) Aircraft.steps r u ∧
      (∃ d : Aircraft.Domain (Aircraft.context p σ code v.cpu).input, Aircraft.Performance r d) ∧
      PathReturn.acceptedRun p code ⟨u,v.fp⟩ = some j ∧
      WorkerReturn.timeThenReturn p code j = some q ∧
      Work.Stored p σ code q.cpu out listed (Flow.copyEnd listed) ∧
      q.cpu.x 8 = dest ∧
      load32 out.mem (Work.dst q.cpu listed 7) =
        WorkerTime.seconds (load32 m.cpu.mem (m.cpu.x 2+44)) (r.permit.1*r.wind.2) := by
  obtain ⟨a,b,c,t,ranA,entA,cRet,ranC,entC,sRet,stable,ft,word⟩ :=
    head_to_tail cos sin frame headCode pc n east co cosine sine
  have dt := domain_eq word domain
  have access (j : M) (loc : j.cpu.pc = WorkerTime.entry) (sp : j.cpu.x 2 = t.cpu.x 2+80)
      (field : j.cpu.x 8 = load32 t.cpu.mem (t.cpu.x 2+72)) :=
    timeAccess j loc (by rw [sp,stable.stack]) (by rw [field,stable.word 72 (by decide)])
  obtain ⟨v,r,u,j,q,out,ranV,e,words,ret,perf,path,time,stored,owner,seconds⟩ :=
    PacketTail.packet_to_copy listed dest ft tailCode sRet.pc (tailAccess t sRet.pc ft)
      flightCode pathCode timeCode returnCode copyCode dt (layout t) (pathMapped t)
      (by rw [stable.stack]; exact map7) (by rw [stable.stack]; exact map8) access copyRanges
  refine ⟨a,b,c,t,v,r,u,j,q,out,ranA,entA,cRet,ranC,entC,sRet,ranV,e,?_,ret,⟨_,perf⟩,path,time,stored,owner,?_⟩
  · intro i hi
    exact (words i hi).trans (word i hi)
  · rw [seconds,stable.word 44 (by decide)]

end GlideRV.Bridge.Glue.Flow.PacketHead
