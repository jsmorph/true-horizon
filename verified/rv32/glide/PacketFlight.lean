import rv32.glide.PacketTailWords
import rv32.glide.FlightTimeCopy
open P4
namespace GlideRV.Bridge.Glue.Flow.PacketTail
set_option maxHeartbeats 8000000
set_option maxRecDepth 35000

variable {p : Platform} {σ : Nat → W} {code : Code} {m t : M} {listed : Bool} {dest : W}

theorem writes_valid (m : M) : ∀ row, row ∈ writes m → row.1 < 11 := by
  intro row h
  simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem preserves (m : M) (base : m.cpu.x 8 = m.cpu.x 2+108)
    (k : W) (live : k.toNat+4 ≤ 108 ∨ (152 ≤ k.toNat ∧ k.toNat+4 ≤ 496)) :
    load32 (packetMemory m) (m.cpu.x 2+k) = load32 m.cpu.mem (m.cpu.x 2+k) := by
  have byte (j : W) (hj : j.toNat < 4) :
      packetMemory m (m.cpu.x 2+(k+j)) = m.cpu.mem (m.cpu.x 2+(k+j)) := by
    apply outside _ _ _ _ (writes_valid m)
    rw [base,delta]
    simp only [UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat]
    have h : (k.toNat+j.toNat)%2^32 = k.toNat+j.toNat := Nat.mod_eq_of_lt (by omega)
    rw [h]
    omega
  have h := byte 0 (by decide)
  rw [UInt32.add_zero] at h
  simp only [load32,UInt32.add_assoc,h,byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

structure Frame (m : M) (listed : Bool) (dest : W) : Prop where
  base : m.cpu.x 8 = m.cpu.x 2+108
  fits : (m.cpu.x 2).toNat+496 ≤ 2^32
  savedLink : load32 m.cpu.mem (m.cpu.x 2+76) = WorkerTime.entry
  field : load32 m.cpu.mem (m.cpu.x 2+72) = m.cpu.x 2+288+WorkerReturn.fieldOffset listed
  owner : load32 m.cpu.mem (m.cpu.x 2+280) = dest
  link : load32 m.cpu.mem (m.cpu.x 2+284) = Flow.returnPC listed

theorem framed (f : Frame m listed dest) (e : Entered m t) :
    PathReturn.CallFrame t.cpu ∧ PathReturn.WorkerFrame t.cpu listed dest := by
  have ptr : t.cpu.x 10 = t.cpu.x 2+108 := by rw [e.arg,e.sp,f.base]
  have keep (k : W) (live : k.toNat+4 ≤ 108 ∨ (152 ≤ k.toNat ∧ k.toNat+4 ≤ 496)) :
      load32 t.cpu.mem (t.cpu.x 2+k) = load32 m.cpu.mem (m.cpu.x 2+k) := by
    rw [e.mem,e.sp]
    exact preserves m f.base k live
  refine ⟨⟨e.ra,ptr,e.base.trans e.arg.symm,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · exact (keep 76 (by decide)).trans f.savedLink
  · rw [e.sp]; exact f.fits
  · rw [keep 72 (by decide),e.sp,f.field]
  · exact (keep 280 (by decide)).trans f.owner
  · exact (keep 284 (by decide)).trans f.link

theorem packet_input (f : Frame m listed dest) (e : Entered m t) (i : Nat) (bound : i < 11) :
    (Aircraft.context p σ code t.cpu).input i = expected m i := by
  change load32 t.cpu.mem (if i < 15 then regs t.cpu 10+UInt32.ofNat (4*i) else _) = _
  rw [ite_eq_left (by omega : i < 15),e.mem]
  change load32 (packetMemory m) (t.cpu.x 10+UInt32.ofNat (4*i)) = _
  rw [e.arg]
  apply packet_word _ _ _ bound
  rw [f.base,UInt32.toNat_add,Nat.mod_eq_of_lt (by have := f.fits; simp only [UInt32.reduceToNat]; omega)]
  have := f.fits
  simp only [UInt32.reduceToNat]
  omega

theorem domain_from_packet (f : Frame m listed dest) (e : Entered m t)
    (d : Aircraft.Domain (expected m)) :
    Aircraft.Domain (Aircraft.context p σ code t.cpu).input := by
  have h := packet_input (p:=p) (σ:=σ) (code:=code) f e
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

-- Access and layout obligations are stated at the actual reached state.
-- They do not supply any values for the flight packet or returned seconds.
theorem packet_to_copy (listed : Bool) (dest : W) (frame : Frame m listed dest)
    (inst : Installed code) (pc : m.cpu.pc = entry) (mapped : Mapped p m)
    (flightCode : Aircraft.Installed code) (pathCode : PathReturn.Installed code)
    (timeCode : WorkerTime.Installed code) (returnCode : WorkerReturn.Installed code)
    (copyCode : if listed then Work.Listed.Loaded code else Work.Destination.Loaded code)
    (domain : Aircraft.Domain (expected m))
    (layout : ∀ t, Entered m t → Layout (Aircraft.context p σ code t.cpu))
    (pathMapped : ∀ t, Entered m t → PathReturn.Mapped p t)
    (map7 : Span.normal p (m.cpu.x 2+16) 4 = true)
    (map8 : Span.normal p (m.cpu.x 2+12) 4 = true)
    (timeAccess : ∀ t, t.cpu.pc = WorkerTime.entry → t.cpu.x 2 = m.cpu.x 2+80 →
      t.cpu.x 8 = load32 m.cpu.mem (m.cpu.x 2+72) →
      WorkerTime.Access p t.cpu ∧ WorkerReturn.Mapped p t)
    (copyRanges : ∀ t q, WorkerReturn.Frame t listed dest → WorkerReturn.Returned t q →
      Work.Ranges p q.cpu listed) :
    ∃ (a : M) (r : Aircraft.Record (Aircraft.context p σ code a.cpu).input)
      (u : State) (t q : M) (v : State),
      run p code 12 m = some a ∧ ∃ e : Entered m a,
      (∀ i, i < 11 → (Aircraft.context p σ code a.cpu).input i = expected m i) ∧
      Aircraft.Returned (Aircraft.context p σ code a.cpu) Aircraft.steps r u ∧
      Aircraft.Performance r (domain_from_packet frame (p:=p) (σ:=σ) (code:=code) e domain) ∧
      PathReturn.acceptedRun p code ⟨u,a.fp⟩ = some t ∧
      WorkerReturn.timeThenReturn p code t = some q ∧
      Work.Stored p σ code q.cpu v listed (Flow.copyEnd listed) ∧
      q.cpu.x 8 = dest ∧
      load32 v.mem (Work.dst q.cpu listed 7) =
        WorkerTime.seconds (load32 m.cpu.mem (m.cpu.x 2+44)) (r.permit.1*r.wind.2) := by
  obtain ⟨a,ran,e⟩ := complete inst pc mapped
  obtain ⟨call,worker⟩ := framed frame e
  have aligned : Address a.cpu := by unfold Address;rw [e.ra];decide +kernel
  have access (t : M) (hpc : t.cpu.pc = WorkerTime.entry) (sp : t.cpu.x 2 = a.cpu.x 2+80)
      (field : t.cpu.x 8 = load32 a.cpu.mem (a.cpu.x 2+72)) :=
    timeAccess t hpc (by rw [sp,e.sp]) (by rw [field,e.mem,e.sp,preserves m frame.base 72 (by decide)])
  obtain ⟨r,u,t,q,v,ret,perf,path,time,stored,owner,seconds⟩ :=
    PathReturn.flight_to_copy a.cpu a.fp listed dest call worker flightCode pathCode timeCode returnCode
      copyCode e.pc aligned (layout a e) (domain_from_packet frame e domain) (pathMapped a e)
      (by rw [e.sp]; exact map7) (by rw [e.sp]; exact map8) access copyRanges
  refine ⟨a,r,u,t,q,v,ran,e,packet_input frame e,ret,perf,path,time,stored,owner,?_⟩
  rw [seconds,e.mem,e.sp,preserves m frame.base 44 (by decide)]

end GlideRV.Bridge.Glue.Flow.PacketTail
