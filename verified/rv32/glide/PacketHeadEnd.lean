import rv32.glide.PacketHeadWords
open P4
namespace GlideRV.Bridge.Glue.Flow.PacketHead
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

variable {p : Platform} {code : Code} {m a b c t : M} {listed : Bool} {dest : W}

-- Requirements for the complete packet in terms of the original
-- compiler registers and two explicitly unproved library results.
def expected (m : M) (cos sin : W) (i : Nat) : W :=
  match i with
  | 0 => m.fp.reg 24
  | 1 => m.fp.reg 23
  | 2 => cos
  | 3 => sin
  | 4 => m.fp.reg 8
  | 5 => m.fp.reg 20
  | 6 => m.fp.reg 18
  | 7 => m.fp.reg 22
  | 8 => m.fp.reg 19
  | 9 => Clamp.pick true (m.fp.reg 21) (m.fp.reg 8)
  | 10 => PacketTail.leWord (m.fp.reg 8) (m.fp.reg 21)
  | _ => 0

theorem head_to_tail (cos sin : W) (frame : PacketTail.Frame m listed dest)
    (inst : Installed code) (pc : m.cpu.pc = entry)
    (n : Span.normal p (m.cpu.x 8) 4 = true)
    (east : Span.normal p (m.cpu.x 8+4) 4 = true)
    (co : Span.normal p (m.cpu.x 8+8) 4 = true)
    (cosine : ∀ a, Entered m a cosPC cosReturn firstMemory →
      ∃ b, TrigReturned a b cosReturn cos)
    (sine : ∀ b c, Entered b c sinPC PacketTail.entry secondMemory →
      c.fp.reg 10 = m.fp.reg 9 → ∃ t, TrigReturned c t PacketTail.entry sin) :
    ∃ a b c t, run p code 5 m = some a ∧ Entered m a cosPC cosReturn firstMemory ∧
      TrigReturned a b cosReturn cos ∧ run p code 5 b = some c ∧ Entered b c sinPC PacketTail.entry secondMemory ∧
      TrigReturned c t PacketTail.entry sin ∧ Stable m t ∧ PacketTail.Frame t listed dest ∧
      (∀ i, i < 11 → PacketTail.expected t i = expected m cos sin i) := by
  obtain ⟨a,ranA,entA⟩ := cosine_call inst pc n east
  obtain ⟨b,cosRet⟩ := cosine a entA
  have sa := prefix_stable frame entA (firstWrites m) (first_valid m) rfl
  have sb := sa.join (trig_stable cosRet)
  have fb := sb.frame frame
  obtain ⟨c,ranC,entC⟩ := sine_call inst cosRet.pc (by rw [sb.ptr];exact co)
  have sc := sb.join (prefix_stable fb entC (secondWrites b) (second_valid b) rfl)
  have angle : c.fp.reg 10 = m.fp.reg 9 := entC.angle.trans (sb.fp 9 (by decide))
  obtain ⟨t,sinRet⟩ := sine b c entC angle
  have st := sc.join (trig_stable sinRet)
  have ft := st.frame frame
  obtain ⟨n0,n1⟩ := first_words frame entA
  obtain ⟨c0,c1,c2⟩ := second_words fb entC
  have t0 := (retained_word sinRet 108 (by decide)).trans (c0.trans
    ((retained_word cosRet 108 (by decide)).trans n0))
  have t1 := (retained_word sinRet 112 (by decide)).trans (c1.trans
    ((retained_word cosRet 112 (by decide)).trans n1))
  have t2 := (retained_word sinRet 116 (by decide)).trans (c2.trans cosRet.result)
  refine ⟨a,b,c,t,ranA,entA,cosRet,ranC,entC,sinRet,st,ft,?_⟩
  intro i hi
  have all : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases all with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change load32 t.cpu.mem (t.cpu.x 8+0) = m.fp.reg 24
    rw [UInt32.add_zero,ft.base];exact t0
  · change load32 t.cpu.mem (t.cpu.x 8+4) = _
    rw [ft.base,UInt32.add_assoc];exact t1
  · change load32 t.cpu.mem (t.cpu.x 8+8) = _
    rw [ft.base,UInt32.add_assoc];exact t2
  · exact sinRet.result
  · exact st.fp 8 (by decide)
  · exact st.fp 20 (by decide)
  · exact st.fp 18 (by decide)
  · exact st.fp 22 (by decide)
  · exact st.fp 19 (by decide)
  · simp only [PacketTail.expected,expected,st.fp 21 (by decide),st.fp 8 (by decide)]
  · simp only [PacketTail.expected,expected,st.fp 21 (by decide),st.fp 8 (by decide)]

end GlideRV.Bridge.Glue.Flow.PacketHead
