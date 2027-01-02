import rv32.glide.PacketHeadStable
open P4
namespace GlideRV.Bridge.Glue.Flow.PacketHead
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000

variable {m a b c : M} {listed : Bool} {dest : W}

theorem first_words (f : PacketTail.Frame m listed dest)
    (e : Entered m a cosPC cosReturn firstMemory) :
    load32 a.cpu.mem (a.cpu.x 2+108) = m.fp.reg 24 ∧
    load32 a.cpu.mem (a.cpu.x 2+112) = m.fp.reg 23 := by
  let base := m.cpu.x 8
  have h : base.toNat+44 ≤ 2^32 := room f
  have h4 : (base+4).toNat = base.toNat+4 := by
    rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have n : load32 (firstMemory m) base = m.fp.reg 24 := by
    unfold firstMemory
    change load32 (store32 (store32 m.cpu.mem (base+0) (m.fp.reg 24)) (base+4) (m.fp.reg 23)) base = _
    rw [UInt32.add_zero]
    exact (Dwell.load_other (p:=base+4) (q:=base) (by omega) (by omega) (by omega) _ _).trans
      (Dwell.load_same _ _ _)
  have east : load32 (firstMemory m) (base+4) = m.fp.reg 23 := by
    unfold firstMemory
    exact Dwell.load_same _ _ _
  have b0 : a.cpu.x 2+108 = base := by rw [e.stack];exact f.base.symm
  have b1 : a.cpu.x 2+112 = base+4 := by
    change a.cpu.x 2+112 = m.cpu.x 8+4
    rw [e.stack,f.base,UInt32.add_assoc]
    rfl
  exact ⟨by rw [b0,e.mem];exact n,by rw [b1,e.mem];exact east⟩

theorem second_words (f : PacketTail.Frame b listed dest)
    (e : Entered b c sinPC PacketTail.entry secondMemory) :
    load32 c.cpu.mem (c.cpu.x 2+108) = load32 b.cpu.mem (b.cpu.x 2+108) ∧
    load32 c.cpu.mem (c.cpu.x 2+112) = load32 b.cpu.mem (b.cpu.x 2+112) ∧
    load32 c.cpu.mem (c.cpu.x 2+116) = b.fp.reg 10 := by
  let base := b.cpu.x 8
  have h : base.toNat+44 ≤ 2^32 := room f
  have h4 : (base+4).toNat = base.toNat+4 := by
    rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have h8 : (base+8).toNat = base.toNat+8 := by
    rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have n : load32 (secondMemory b) base = load32 b.cpu.mem base := by
    unfold secondMemory
    exact Dwell.load_other (p:=base+8) (q:=base) (by omega) (by omega) (by omega) _ _
  have east : load32 (secondMemory b) (base+4) = load32 b.cpu.mem (base+4) := by
    unfold secondMemory
    exact Dwell.load_other (p:=base+8) (q:=base+4) (by omega) (by omega) (by omega) _ _
  have co : load32 (secondMemory b) (base+8) = b.fp.reg 10 := by
    unfold secondMemory
    exact Dwell.load_same _ _ _
  have b0 : b.cpu.x 2+108 = base := f.base.symm
  have b1 : b.cpu.x 2+112 = base+4 := by
    change b.cpu.x 2+112 = b.cpu.x 8+4
    rw [f.base,UInt32.add_assoc];rfl
  have b2 : b.cpu.x 2+116 = base+8 := by
    change b.cpu.x 2+116 = b.cpu.x 8+8
    rw [f.base,UInt32.add_assoc];rfl
  rw [e.stack,b0,b1,b2,e.mem]
  exact ⟨n,east,co⟩

end GlideRV.Bridge.Glue.Flow.PacketHead
