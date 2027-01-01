import rv32.glide.Ingress
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {j : Trip p σ code}
    {f : Bool} {v : Values} {s t : State} {post : Bytes}

-- A sampled row is identified by its execution, without specifying its
-- score, seconds, destination address or any of the final result bytes.
def Issued (j : Trip p σ code) (v : Values) (s t : State) (f : Bool) :=
  ∃ dest rom rest u m, Caller j f dest rom v rest ∧
    run p σ code (Field.steps j.heights.length) j.terrain = some u ∧
    Score.project u rom = some (0x40104bce,m) ∧
    execute (regs j.terrain 2) (regs j.terrain 9) m v rest = some s ∧
    Work.Stored p σ code s t f (copyEnd f)

theorem issue (dest : W) (rom : Bytes) (rest : State) (h : Caller j f dest rom v rest) :
    ∃ s t, regs s 8 = dest ∧ Issued j v s t f := by
  obtain ⟨_,_,u,m,s,t,_,_,_,field,score,back,base,_,copied,_⟩ := through_copy j f dest rom v rest h
  exact ⟨s,t,base,dest,rom,rest,u,m,h,field,score,back,copied⟩

-- The copy may have multiple path witnesses. Its memory is uniquely
-- determined. Neither a path witness nor a gap can choose the score.
theorem Issued.result (h : Issued j v s t f) :
    Work.Ranges p s f ∧ Work.Stored p σ code s t f (copyEnd f) ∧
    (∀ post, Sweep p σ code s t f post → Origin j v (Work.capture post) (Work.offset s f)) := by
  obtain ⟨dest,rom,rest,u,m,caller,field,score,back,copied⟩ := h
  obtain ⟨route,_,u',m',s',t',der,_,_,ran,write,out,_,layout,exec,word,time,_⟩ :=
    through_copy j f dest rom v rest caller
  have hu := Option.some.inj (ran.symm.trans field)
  subst u'
  have hm := (Prod.mk.inj (Option.some.inj (write.symm.trans score))).2
  subst m'
  have hs := Option.some.inj (out.symm.trans back)
  subst s'
  have memory := copied.memory.trans exec.memory.symm
  exact ⟨layout,copied,origin_image der layout copied (by rw [memory];exact word)
    (by rw [memory];exact time)⟩

-- Conditions on address layout and external writes only. Protect
-- completed rows even while the next numerical calculation is running.
structure IsolatedRow (j : Trip p σ code) (v : Values) (f : Bool)
    (base : W) (n : Nat) (u : State) (rom m : Bytes) : Prop where
  air : ∀ i : Nat, 412 ≤ i → i < 416+40*n →
    ∀ k, k < j.air.size → ¬base+UInt32.ofNat i-j.air.slot k < 4
  transfer : ∀ a, run p σ code Aircraft.steps j.plane = some a →
    Work.Prefix base n a.mem j.terrain.mem
  field : ∀ i : Nat, 412 ≤ i → i < 416+40*n →
    ∀ k, k < j.field.size → ¬base+UInt32.ofNat i-j.field.slot k < 4
  floating : load32 u.mem (regs u 2+104) ≠ 0 → Work.Prefix base n u.mem rom
  apart : ∀ i : Nat, 412 ≤ i → i < 416+40*n →
    ¬(base+UInt32.ofNat i-row (regs j.terrain 2) f).toNat < 40
  path : Work.Prefix base n (saveSpare m (row (regs j.terrain 2) f+12) v 0 4 8) v.scratch

def Guarded (j : Trip p σ code) (v : Values) (s t : State) (f : Bool) (base : W) (n : Nat) :=
  ∃ dest rom rest u m, Caller j f dest rom v rest ∧
    run p σ code (Field.steps j.heights.length) j.terrain = some u ∧
    Score.project u rom = some (0x40104bce,m) ∧
    execute (regs j.terrain 2) (regs j.terrain 9) m v rest = some s ∧
    Work.Stored p σ code s t f (copyEnd f) ∧ IsolatedRow j v f base n u rom m

variable {base : W} {n : Nat}

theorem Guarded.issued (h : Guarded j v s t f base n) : Issued j v s t f := by
  obtain ⟨dest,rom,rest,u,m,caller,field,score,back,copy,_⟩ := h
  exact ⟨dest,rom,rest,u,m,caller,field,score,back,copy⟩

theorem row_separation (a b : W) (far : ¬(a-b).toNat < 40) (k : W) (small : k.toNat ≤ 36) :
    ¬a-(b+k) < 4 := by
  have split : a-(b+k) = a-b-k := by
    have eq : a-b-k+(b+k) = a := by
      rw [UInt32.add_comm b k,←UInt32.add_assoc,UInt32.sub_add_cancel,UInt32.sub_add_cancel]
    exact ((congrArg (fun x => x-(b+k)) eq).symm.trans (UInt32.add_sub_cancel _ _))
  have := UInt32.toNat_lt (a-b)
  rw [split,UInt32.lt_iff_toNat_lt,UInt32.toNat_sub]
  simp only [UInt32.reduceToNat]
  omega

theorem IsolatedRow.stores {u : State} {m rom : Bytes} (h : IsolatedRow j v f base n u rom m) :
    Work.Prefix base n m (finalMemory (regs j.terrain 2) f m v) := by
  intro i lo hi
  let a := base+UInt32.ofNat i
  let b := row (regs j.terrain 2) f
  have sep := row_separation a b (h.apart i lo hi)
  have byte : afterSpare (regs j.terrain 2) f m v a = saveSpare m (b+12) v 0 4 8 a := by
    unfold afterSpare callMemory
    split
    · rfl
    · exact h.path i lo hi
  change store32 (afterSpare (regs j.terrain 2) f m v) (b+28) v.seconds a = m a
  rw [store32,ite_eq_right (sep 28 (by decide)),byte,saveSpare,patch]
  have flag : ¬(a-(b+12+8)).toNat < 1 := by
    rw [UInt32.add_assoc]
    have x := sep (12+8) (by decide)
    rw [UInt32.lt_iff_toNat_lt] at x
    simp only [UInt32.reduceToNat] at x
    omega
  rw [ite_eq_right flag,store32,UInt32.add_assoc b 12 4,ite_eq_right (sep (12+4) (by decide)),
      store32,UInt32.add_zero,ite_eq_right (sep 12 (by decide))]

theorem Guarded.preserve (h : Guarded j v s t f base n) :
    Work.Prefix base n j.plane.mem s.mem := by
  obtain ⟨dest,rom,rest,u,m,caller,ran,write,out,_,iso⟩ := h
  obtain ⟨a,pc,link,entry⟩ := caller.site
  obtain ⟨_,_,ra,_⟩ := transfer site_1074810302_good p σ code a pc link
  rw [←entry] at ra
  have saved := field_frame caller.packet caller.pointer ra caller.saved ran write (caller.library u ran)
  have back := (returned _ _ _ _ v rest saved).1
  rw [caller.pointer] at out
  have mem : s.mem = finalMemory (regs j.terrain 2) f m v := by
    rw [Option.some.inj (out.symm.trans back)];rfl
  obtain ⟨_,der⟩ := trip_image j
  obtain ⟨_,plane,air,_⟩ := der.source
  obtain ⟨_,u',field,_⟩ := der.field
  have hu : u' = u := Option.some.inj (field.ran.symm.trans ran)
  subst u'
  have effect := Score.store_image u (field.pc.trans ra) rom
  dsimp only at effect
  have store := (Prod.mk.inj (Option.some.inj (write.symm.trans effect))).2
  have address : regs u 9 = row (regs j.terrain 2) f+12 :=
    (field.preserved 9 (by decide) (by decide)).trans caller.pointer
  intro i lo hi
  rw [mem,iso.stores i lo hi,store,address,store32,UInt32.add_assoc (row _ _) 12 12,
    ite_eq_right (row_separation _ _ (iso.apart i lo hi) (12+12) (by decide))]
  have kept : u.mem (base+UInt32.ofNat i) = j.plane.mem (base+UInt32.ofNat i) :=
    (field.outside _ (iso.field i lo hi)).trans
      ((iso.transfer plane air.ran i lo hi).trans (air.outside _ (iso.air i lo hi)))
  split
  · exact kept
  · rename_i called
    exact (iso.floating called i lo hi).trans kept

-- Construct a row step from the call-site conditions. The input count
-- is read before flight. The count used by the later assembly copy
-- follows from isolation, even before assuming a continuation exists.
theorem guard_image (rom : Bytes) (rest : State) (h : Caller j f base rom v rest)
    (entry : (load32 j.plane.mem (base+412)).toNat = n)
    (safe : ∀ u m, run p σ code (Field.steps j.heights.length) j.terrain = some u →
      Score.project u rom = some (0x40104bce,m) → IsolatedRow j v f base n u rom m) :
    ∃ s t, regs s 8 = base ∧ (Work.count s).toNat = n ∧ Guarded j v s t f base n := by
  obtain ⟨_,_,u,m,s,t,_,_,_,field,score,back,ptr,_,copied,_⟩ := through_copy j f base rom v rest h
  have step : Guarded j v s t f base n :=
    ⟨base,rom,rest,u,m,h,field,score,back,copied,safe u m field score⟩
  have kept : load32 s.mem (base+412) = load32 j.plane.mem (base+412) :=
    step.preserve.word 412 (by decide) (by omega)
  exact ⟨s,t,ptr,by rw [Work.count,Work.countAt,ptr,kept,entry],step⟩
end GlideRV.Bridge.Glue.Flow
