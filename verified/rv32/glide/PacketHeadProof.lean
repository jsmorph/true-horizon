import rv32.glide.PacketHeadMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.PacketHead
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

variable {p : Platform} {code : Code} {m : M}

def firstMemory (m : M) :=
  store32 (store32 m.cpu.mem (m.cpu.x 8+0) (m.fp.reg 24)) (m.cpu.x 8+4) (m.fp.reg 23)
def secondMemory (m : M) := store32 m.cpu.mem (m.cpu.x 8+8) (m.fp.reg 10)

structure Entered (m t : M) (target link : W) (memory : M → Bytes) : Prop where
  pc : t.cpu.pc = target
  link : t.cpu.x 1 = link
  stack : t.cpu.x 2 = m.cpu.x 2
  ptr : t.cpu.x 8 = m.cpu.x 8
  angle : t.fp.reg 10 = m.fp.reg 9
  mem : t.cpu.mem = memory m
  fps : ∀ r, r ≠ 10 → r ≠ 15 → t.fp.reg r = m.fp.reg r

theorem first_ready (pc : m.cpu.pc = entry)
    (n : Span.normal p (m.cpu.x 8) 4 = true)
    (e : Span.normal p (m.cpu.x 8+4) 4 = true) : Ready p m first := by
  simp only [Ready,first,access,execute,PathCall.execute,PacketTail.save,WorkerTime.set,
    UInt32.add_zero]
  repeat' apply And.intro
  all_goals first | exact True.intro | exact rfl | exact n | exact e | (rw [pc] <;> decide +kernel)

theorem second_ready (pc : m.cpu.pc = cosReturn)
    (c : Span.normal p (m.cpu.x 8+8) 4 = true) : Ready p m second := by
  simp only [Ready,second,access,execute,PathCall.execute,PacketTail.save,WorkerTime.set]
  repeat' apply And.intro
  all_goals first | exact True.intro | exact rfl | exact c | (rw [pc] <;> decide +kernel)

theorem first_entered (pc : m.cpu.pc = entry) :
    Entered m (follow m first) cosPC cosReturn firstMemory := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,?_⟩
  · change (m.cpu.pc+4+4+4+0x19a000+0xfffffdb6) &&& 0xfffffffe = _
    rw [pc];decide +kernel
  · change m.cpu.pc+4+4+4+4+4 = _
    rw [pc];decide +kernel
  · intro r ne _
    change (Clamp.put m.fp 10 (m.fp.reg 9)).reg r = _
    simp [Clamp.put,ne]

theorem second_entered (pc : m.cpu.pc = cosReturn) :
    Entered m (follow m second) sinPC PacketTail.entry secondMemory := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,?_⟩
  · change (m.cpu.pc+4+4+2+0x19a000+0xfffffeae) &&& 0xfffffffe = _
    rw [pc];decide +kernel
  · change m.cpu.pc+4+4+2+4+4 = _
    rw [pc];decide +kernel
  · intro r ne1 ne2
    change (Clamp.put (Clamp.put m.fp 15 (m.fp.reg 10)) 10 (m.fp.reg 9)).reg r = _
    simp [Clamp.put,ne1,ne2]

theorem cosine_call (inst : Installed code) (pc : m.cpu.pc = entry)
    (n : Span.normal p (m.cpu.x 8) 4 = true)
    (e : Span.normal p (m.cpu.x 8+4) 4 = true) :
    ∃ a, run p code 5 m = some a ∧ Entered m a cosPC cosReturn firstMemory := by
  exact ⟨follow m first,trace inst m first (fun _ h => List.mem_append_left _ h)
    (first_ready pc n e),first_entered pc⟩

theorem sine_call (inst : Installed code) (pc : m.cpu.pc = cosReturn)
    (c : Span.normal p (m.cpu.x 8+8) 4 = true) :
    ∃ b, run p code 5 m = some b ∧ Entered m b sinPC PacketTail.entry secondMemory := by
  exact ⟨follow m second,trace inst m second (fun _ h => List.mem_append_right _ h)
    (second_ready pc c),second_entered pc⟩

-- This is the boundary obligation for the *actual linked* library
-- routine, not an implementation of that routine or a claim about its
-- error. The result word and the live frame retention must be justified
-- independently before this path can be called completely verified.
def retainedFP : List R := [8,9,18,19,20,21,22,23,24,25,26,27]
structure TrigReturned (a t : M) (link value : W) : Prop where
  pc : t.cpu.pc = link
  stack : t.cpu.x 2 = a.cpu.x 2
  ptr : t.cpu.x 8 = a.cpu.x 8
  result : t.fp.reg 10 = value
  fp : ∀ r, r ∈ retainedFP → t.fp.reg r = a.fp.reg r
  memory : ∀ addr, (addr-a.cpu.x 2).toNat < 496 → t.cpu.mem addr = a.cpu.mem addr

theorem retained_word {a t : M} {link value : W} (c : TrigReturned a t link value)
    (k : W) (bound : k.toNat+4 ≤ 496) :
    load32 t.cpu.mem (t.cpu.x 2+k) = load32 a.cpu.mem (a.cpu.x 2+k) := by
  rw [c.stack]
  have h (j : W) (hj : j.toNat < 4) :
      t.cpu.mem (a.cpu.x 2+(k+j)) = a.cpu.mem (a.cpu.x 2+(k+j)) := by
    apply c.memory
    have eq : a.cpu.x 2+(k+j)-a.cpu.x 2 = k+j := by
      rw [UInt32.add_comm,UInt32.add_sub_cancel]
    rw [eq,UInt32.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  have h0 := h 0 (by decide)
  rw [UInt32.add_zero] at h0
  simp only [load32,UInt32.add_assoc,h0,h 1 (by decide),h 2 (by decide),h 3 (by decide)]

end GlideRV.Bridge.Glue.Flow.PacketHead
