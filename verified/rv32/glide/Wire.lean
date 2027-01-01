import rv32.glide.Bridge
open P4
namespace GlideRV.Bridge
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

variable {c : Context} {pc : W} {n : Nat} {r : Known} {m : Regs}

-- A published word is read-only and lies outside the output and stack.
structure Source (c : Context) (a w : W) : Prop where
  aligned : a % 4 = 0
  normal : c.p.device a = false
  readable : c.p.mapped a 4 = true
  apart : ∀ k : W, k < 4 → ∀ i, i < c.size → ¬ a+k-c.slot i < 4
  value : load32 c.entry.mem a = w

theorem At.source (h : At c pc n r m) (d a k : Nat) (x v : W)
    (found : (c.code pc).bind decode = some (.lw (reg d) (reg a) (field 4096 k)))
    (bounds : (0 < d ∧ d < 32) ∧ a < 32)
    (hx : r a = some x) (src : Source c (x + sext 12 (k%4096)) v) :
    At c (pc+4) (n+1) (put r d v) m := by
  apply h.assign d _ found bounds.1
  intro s f z
  have ex : s.x (reg a) = x := f a bounds.2 _ hx
  let y := x + sext 12 (k%4096)
  have same (j : W) (hj : j < 4) := z.outside (y+j) (src.apart _ hj)
  have zero := same 0 (by decide)
  rw [UInt32.add_zero] at zero
  have value : load32 s.mem y = v := by
    rw [←src.value,load32,load32,zero,same 1 (by decide),same 2 (by decide),same 3 (by decide)]
  simp only [exec,loadWord,ex,show (field 4096 k).val = k%4096 from rfl,src.aligned,
    src.normal,src.readable,ne_eq,not_true_eq_false,Bool.false_eq_true,↓reduceIte]

  rw [show load32 s.mem (x + sext 12 (k%4096)) = v from value]
  rfl

theorem At.branch (h : At c pc n r m) (a b : Nat) (x y dst : W)
    {l j k i} (found : (c.code pc).bind decode = some (.beq (reg a) (reg b) l j k i))
    (bounds : a < 32 ∧ b < 32 ∧ (pc+bOffset l j k i) % 2 = 0)
    (hx : r a = some x) (hy : r b = some y)
    (target : (if x = y then pc+bOffset l j k i else pc+4) = dst) :
    At c dst (n+1) r m := by
  obtain ⟨s,ran,rfl,f,z⟩ := h
  have ha : s.x (reg a) = x := f a bounds.1 _ hx
  have hb : s.x (reg b) = y := f b bounds.2.1 _ hy
  have st : step c.p c.σ c.code s = some {s with pc := dst} := by
    rw [one found,←target]
    simp only [exec,ha,hb,P4.jump,bounds.2.2,↓reduceIte]
    split <;> rfl
  exact ⟨_,advance ran st,rfl,f,z.slots,z.outside,z.trace,z.reads⟩

theorem At.back (h : At c pc n r m) (dst : W)
    {l j k i} (found : (c.code pc).bind decode = some (.jal 0 l j k i))
    (target : pc+jOffset l j k i = dst ∧ dst % 2 = 0) :
    At c dst (n+1) r m := by
  obtain ⟨s,ran,rfl,f,z⟩ := h
  have st : step c.p c.σ c.code s = some {s with pc := dst} := by
    rw [one found]
    simp [exec,State.setX,target.1,P4.jump,target.2]
  exact ⟨_,advance ran st,rfl,f,z.slots,z.outside,z.trace,z.reads⟩

-- Narrow the known register set or change notation for the same frame.
theorem At.weaken (h : At c pc n r m) {r' : Known} {m' : Regs}
    (keep : ∀ j, j < 32 → ∀ w, r' j = some w → r j = some w)
    (same : ∀ i, i < c.size → m i = m' i) : At c pc n r' m' := by
  obtain ⟨s,ran,pos,f,z⟩ := h
  exact ⟨s,ran,pos,fun j hj w hw => f j hj w (keep j hj w hw),
    fun i hi => (z.slots i hi).trans (same i hi),z.outside,z.trace,z.reads⟩

end GlideRV.Bridge
