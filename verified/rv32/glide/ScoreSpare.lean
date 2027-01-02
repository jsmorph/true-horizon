import rv32.glide.SpareFields
import rv32.glide.SpareBack
open P4
namespace GlideRV.Bridge.Glue.Flow.SpareReturn
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

variable {m t : M} {p : Platform} {code : Code}
structure Frame (m : M) (field : W) : Prop where
  room : (m.cpu.x 9).toNat+16 ≤ 2^32
  apart : (m.cpu.x 2).toNat+160 ≤ (m.cpu.x 9).toNat
  ptr : m.cpu.x 9 = field+12
  link : load32 m.cpu.mem (m.cpu.x 2+156) = back.pc
  owner : load32 m.cpu.mem (m.cpu.x 2+152) = field

-- The score store cannot clobber any word of the 160-byte callee frame.
theorem score_frame {field word feet distance ground : W}
    (f : Frame m field) (r : WorkerScore.Result m t word feet distance ground)
    (k : W) (live : k.toNat+4 ≤ 160) :
    load32 t.cpu.mem (t.cpu.x 2+k) = load32 m.cpu.mem (m.cpu.x 2+k) := by
  rw [r.memory,r.stack]
  have a : (m.cpu.x 9+12).toNat = (m.cpu.x 9).toNat+12 := by
    have z := field_positions (m.cpu.x 9) f.room 12 (by decide)
    simpa only [UInt32.reduceToNat] using z
  have b : (m.cpu.x 2+k).toNat = (m.cpu.x 2).toNat+k.toNat := by
    rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by have := f.apart;have := f.room;omega)]
  have room := f.room
  have apart := f.apart
  exact Dwell.load_other (p:=m.cpu.x 9+12) (q:=m.cpu.x 2+k) (by omega) (by omega) (by omega) _ _

theorem exit_to_path {field word feet distance ground : W}
    (f : Frame m field) (r : WorkerScore.Result m t word feet distance ground)
    (inst : Installed code) (ok : Mapped p t)
    (jump : BackInstalled code) (call : PathCall.Installed code) :
    ∃ u a, run p code 13 t = some u ∧ Done t u ∧
      backTick code u = some (WorkerTime.jump u PathCall.entry) ∧
      PathCall.run code 4 (WorkerTime.jump u PathCall.entry) = some a ∧
      PathCall.Entered (WorkerTime.jump u PathCall.entry) a ∧
      Fields u (field+12) feet distance ground word ∧
      a.cpu.x 8 = field ∧ a.cpu.x 2 = m.cpu.x 2+160 ∧ a.cpu.x 10 = m.cpu.x 2+188 ∧
      a.cpu.mem = u.cpu.mem := by
  have saved := (score_frame f r 156 (by decide)).trans f.link
  obtain ⟨u,a,ran,e,j,c,ent,_,sp,arg,owner,mem⟩ :=
    return_to_path inst r.pc ok saved jump call
  have fields := field_result r e f.room
  rw [f.ptr] at fields
  refine ⟨u,a,ran,e,j,c,ent,fields,?_,?_,?_,ent.mem⟩
  · exact owner.trans ((score_frame f r 152 (by decide)).trans f.owner)
  · rw [sp,r.stack]
  · rw [arg,r.stack]

-- Explicit ROM memory contract: the entire Spare and judge stack region
-- must be retained. The ROM implementation itself remains an obligation.
structure RomFrame (a b : M) (field : W) : Prop where
  retained : ∀ addr, (addr-a.cpu.x 2).toNat < 656 → b.cpu.mem addr = a.cpu.mem addr
  resultPtr : (a.cpu.x 9-a.cpu.x 2).toNat + 16 ≤ 656

theorem rom_word {a b : M} {field : W} (ret : WorkerScore.Converted a b)
    (h : RomFrame a b field) (k : W) (live : k.toNat+4 ≤ 656) :
    load32 b.cpu.mem (b.cpu.x 2+k) = load32 a.cpu.mem (a.cpu.x 2+k) := by
  rw [ret.stack]
  have eq (j : W) (hj : j.toNat < 4) :
      b.cpu.mem (a.cpu.x 2+(k+j)) = a.cpu.mem (a.cpu.x 2+(k+j)) := by
    apply h.retained
    have delta' : a.cpu.x 2+(k+j)-a.cpu.x 2 = k+j := by rw [UInt32.add_comm,UInt32.add_sub_cancel]
    rw [delta',UInt32.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  have e := eq 0 (by decide)
  rw [UInt32.add_zero] at e
  simp only [load32,UInt32.add_assoc,e,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]

theorem rom_frame {a b : M} {field : W} (f : Frame m field) (e : WorkerScore.RomEntry m a)
    (ret : WorkerScore.Converted a b) (h : RomFrame a b field) : Frame b field := by
  have ptr := ret.owner.trans e.ptr
  have sp := ret.stack.trans e.sp
  refine ⟨?_,?_,ptr.trans f.ptr,?_,?_⟩
  · rw [ptr];exact f.room
  · rw [ptr,sp];exact f.apart
  · rw [rom_word ret h 156 (by decide),e.sp,e.mem,f.link]
  · rw [rom_word ret h 152 (by decide),e.sp,e.mem,f.owner]

theorem zero_to_path (field : W) (f : Frame m field)
    (scoreCode : WorkerScore.Installed code) (pc : m.cpu.pc = WorkerScore.entry)
    (scoreMap : Span.normal p (m.cpu.x 2+104) 4 = true) (zero : WorkerScore.score m = 0)
    (access : WorkerScore.Access p m) (inst : Installed code)
    (ok : ∀ t, WorkerScore.Result m t 0 0xc7c34f80 0 0 → Mapped p t)
    (jump : BackInstalled code) (call : PathCall.Installed code) :
    ∃ t u a, WorkerScore.Steps p code m t 13 ∧ WorkerScore.Result m t 0 0xc7c34f80 0 0 ∧
      run p code 13 t = some u ∧ Done t u ∧
      backTick code u = some (WorkerTime.jump u PathCall.entry) ∧
      PathCall.run code 4 (WorkerTime.jump u PathCall.entry) = some a ∧
      Fields u (field+12) 0xc7c34f80 0 0 0 ∧
      a.cpu.x 8 = field ∧ a.cpu.x 2 = m.cpu.x 2+160 ∧ a.cpu.mem = u.cpu.mem := by
  obtain ⟨t,ran,r⟩ := WorkerScore.score_zero scoreCode pc scoreMap zero access
  obtain ⟨u,a,ext,e,j,c,_,fields,owner,sp,_,mem⟩ := exit_to_path f r inst (ok t r) jump call
  exact ⟨t,u,a,ran,r,ext,e,j,c,fields,owner,sp,mem⟩

-- A nonzero score uses the linked signed64 argument construction,
-- the explicitly assumed ROM conversion and retention, then the
-- actual score stores, epilogue and second Ask::path call.
theorem nonzero_to_path (field : W) (f : Frame m field)
    (scoreCode : WorkerScore.Installed code) (pc : m.cpu.pc = WorkerScore.entry)
    (scoreMap : Span.normal p (m.cpu.x 2+104) 4 = true)
    (alongMap : Span.normal p (m.cpu.x 2+108) 4 = true) (nz : WorkerScore.score m ≠ 0)
    (library : ∀ a, WorkerScore.RomEntry m a →
      ∃ b, WorkerScore.Converted a b ∧ WorkerScore.Access p b ∧ RomFrame a b field)
    (inst : Installed code)
    (ok : ∀ b t, WorkerScore.Result b t (WorkerScore.score m) (WorkerScore.feetOf (WorkerScore.score m))
      (WorkerScore.alongValue (WorkerScore.along m)) (WorkerScore.groundValue (WorkerScore.along m)) → Mapped p t)
    (jump : BackInstalled code) (call : PathCall.Installed code) :
    ∃ a b t u v, WorkerScore.Steps p code m a 10 ∧ WorkerScore.RomEntry m a ∧
      WorkerScore.Converted a b ∧ RomFrame a b field ∧ WorkerScore.Steps p code b t 13 ∧
      run p code 13 t = some u ∧ Done t u ∧ backTick code u = some (WorkerTime.jump u PathCall.entry) ∧
      PathCall.run code 4 (WorkerTime.jump u PathCall.entry) = some v ∧
      Fields u (field+12) (WorkerScore.feetOf (WorkerScore.score m)) (WorkerScore.alongValue (WorkerScore.along m))
        (WorkerScore.groundValue (WorkerScore.along m)) (WorkerScore.score m) ∧
      v.cpu.x 8 = field ∧ v.cpu.x 2 = m.cpu.x 2+160 ∧ v.cpu.mem = u.cpu.mem := by
  obtain ⟨a,pre,e⟩ := WorkerScore.enter_rom scoreCode pc scoreMap alongMap nz
  obtain ⟨b,ret,access,retained⟩ := library a e
  have ran := WorkerScore.mature_run scoreCode ret.pc access
  have r := WorkerScore.mature_result b
  have codeWord : b.cpu.x 8 = WorkerScore.score m := ret.score.trans e.codeWord
  have alongWord : b.cpu.x 18 = WorkerScore.along m := ret.along.trans e.pathWord
  have value : b.fp.reg 10 = FP32.fromInt (((WorkerScore.score m).toNat : Int)-2000000000) := by
    rw [ret.conversion,e.input]
  rw [codeWord,alongWord,value] at r
  have eq : WorkerScore.feetOf (WorkerScore.score m) =
      WorkerScore.feetValue (FP32.fromInt (((WorkerScore.score m).toNat : Int)-2000000000)) := by
    unfold WorkerScore.feetOf
    rw [ite_eq_right nz]
  rw [←eq] at r
  have fb := rom_frame f e ret retained
  obtain ⟨u,v,ext,out,j,c,_,fields,owner,sp,_,mem⟩ :=
    exit_to_path fb r inst (ok b _ r) jump call
  exact ⟨a,b,_,u,v,pre,e,ret,retained,ran,ext,out,j,c,fields,owner,
    sp.trans (congrArg (·+160) (ret.stack.trans e.sp)),mem⟩

end GlideRV.Bridge.Glue.Flow.SpareReturn
