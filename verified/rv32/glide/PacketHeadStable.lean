import rv32.glide.PacketHeadProof
open P4
namespace GlideRV.Bridge.Glue.Flow.PacketHead
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

variable {p : Platform} {code : Code} {m a b c t : M} {listed : Bool} {dest : W}

def Live (k : W) : Prop := k.toNat+4 ≤ 108 ∨ (152 ≤ k.toNat ∧ k.toNat+4 ≤ 496)

instance (k : W) : Decidable (Live k) := by unfold Live; infer_instance

structure Stable (m t : M) : Prop where
  stack : t.cpu.x 2 = m.cpu.x 2
  ptr : t.cpu.x 8 = m.cpu.x 8
  word : ∀ k, Live k → load32 t.cpu.mem (t.cpu.x 2+k) = load32 m.cpu.mem (m.cpu.x 2+k)
  fp : ∀ r, r ∈ retainedFP → t.fp.reg r = m.fp.reg r

theorem Stable.join (h : Stable m a) (g : Stable a b) : Stable m b :=
  ⟨g.stack.trans h.stack,g.ptr.trans h.ptr,fun k hk => (g.word k hk).trans (h.word k hk),
    fun r hr => (g.fp r hr).trans (h.fp r hr)⟩

theorem Stable.frame (h : Stable m t) (f : PacketTail.Frame m listed dest) :
    PacketTail.Frame t listed dest := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [h.ptr,h.stack,f.base]
  · rw [h.stack];exact f.fits
  · exact (h.word 76 (by decide +kernel)).trans f.savedLink
  · rw [h.word 72 (by decide +kernel),h.stack,f.field]
  · exact (h.word 280 (by decide +kernel)).trans f.owner
  · exact (h.word 284 (by decide +kernel)).trans f.link

theorem retained_ne (r : R) (h : r ∈ retainedFP) : r ≠ 10 ∧ r ≠ 15 := by
  simp only [retainedFP,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem written_preserve (base : m.cpu.x 8 = m.cpu.x 2+108) (xs : List (Nat × W))
    (valid : ∀ row, row ∈ xs → row.1 < 11) (k : W) (live : Live k) :
    load32 (PacketTail.written (m.cpu.x 8) m.cpu.mem xs) (m.cpu.x 2+k) = load32 m.cpu.mem (m.cpu.x 2+k) := by
  have byte (j : W) (hj : j.toNat < 4) :
      PacketTail.written (m.cpu.x 8) m.cpu.mem xs (m.cpu.x 2+(k+j)) = m.cpu.mem (m.cpu.x 2+(k+j)) := by
    apply PacketTail.outside _ _ _ _ valid
    rw [base,delta]
    unfold Live at live
    simp only [UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat]
    rw [Nat.mod_eq_of_lt (show k.toNat+j.toNat < 2^32 by omega)]
    omega
  have h := byte 0 (by decide)
  rw [UInt32.add_zero] at h
  simp only [load32,UInt32.add_assoc,h,byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

def firstWrites (m : M) : List (Nat × W) := [(0,m.fp.reg 24),(1,m.fp.reg 23)]
def secondWrites (m : M) : List (Nat × W) := [(2,m.fp.reg 10)]

theorem first_valid (m : M) : ∀ row, row ∈ firstWrites m → row.1 < 11 := by
  intro row h
  simp only [firstWrites,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> omega

theorem second_valid (m : M) : ∀ row, row ∈ secondWrites m → row.1 < 11 := by
  intro row h
  simp only [secondWrites,List.mem_cons,List.not_mem_nil,or_false] at h
  subst row
  omega

theorem prefix_stable {target link : W} {mem : M → Bytes}
    (f : PacketTail.Frame m listed dest) (e : Entered m a target link mem)
    (xs : List (Nat × W)) (valid : ∀ row, row ∈ xs → row.1 < 11)
    (same : mem m = PacketTail.written (m.cpu.x 8) m.cpu.mem xs) :
    Stable m a := by
  refine ⟨e.stack,e.ptr,?_,?_⟩
  · intro k hk
    rw [e.mem,e.stack,same]
    exact written_preserve f.base xs valid k hk
  · intro r h
    have h' := retained_ne r h
    exact e.fps r h'.1 h'.2

theorem trig_stable {link value : W} (e : TrigReturned m a link value) : Stable m a := by
  refine ⟨e.stack,e.ptr,?_,e.fp⟩
  intro k hk
  unfold Live at hk
  exact retained_word e k (by omega)

theorem room (f : PacketTail.Frame m listed dest) : (m.cpu.x 8).toNat+44 ≤ 2^32 := by
  rw [f.base,UInt32.toNat_add,Nat.mod_eq_of_lt (by have := f.fits;simp only [UInt32.reduceToNat];omega)]
  have := f.fits
  simp only [UInt32.reduceToNat]
  omega


end GlideRV.Bridge.Glue.Flow.PacketHead
