import rv32.glide.Bridge

open P4
namespace GlideRV.Bridge
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

-- Require the array to be readable on entry and disjoint from the
-- packet and stack. Zero samples require no readable pointer.
def Separate (c : Context) : W → List W → Prop
  | _, [] => True
  | a, _::xs =>
    (∀ k : W, k < 4 → ∀ i, i < c.size → ¬ a+k-c.slot i < 4) ∧ Separate c (a+4) xs

structure Samples (c : Context) (xs : List W) : Prop where
  array : Stream.ArrayAt c.p c.entry.mem (regs c.entry 11) xs
  apart : Separate c (regs c.entry 11) xs
  stop : 0 < (c.input 4).toNat
  stride : 0 < (c.input 3).toNat
  rate : 0 < (c.input 1).toNat
  length : ∀ j : Nat, j ≤ xs.length ↔ j*(c.input 3).toNat < (c.input 4).toNat ∧
    j*(c.input 3).toNat*(c.input 1).toNat ≤ 750000000

variable {c : Context} {pc : W} {n : Nat} {r : Known} {m : Regs} {xs : List W}

theorem Samples.count (a : Samples c xs) {y}
    (planCall : On pc_plan app_plan plan [c.input 4,c.input 3,c.input 1] y) :
    y.1.toNat = xs.length := by
  obtain ⟨x,h,args⟩ := planCall
  simp at args
  have q := post plan_file.2.2 h
  simp only [PlanRule,args] at q
  specialize q a.stop a.stride a.rate
  exact Nat.le_antisymm ((a.length _).mpr ((q _).mp (Nat.le_refl _)))
    ((q _).mpr ((a.length _).mp (Nat.le_refl _)))

theorem Memory.stable {s : State} (h : Memory c m s) {a : W}
    (arr : Stream.ArrayAt c.p c.entry.mem a xs) (apart : Separate c a xs) :
    Stream.ArrayAt c.p s.mem a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨read,eq,tail⟩ := arr
    obtain ⟨d,sep⟩ := apart
    have w (k : W) (hk : k < 4) := h.outside (a+k) (d k hk)
    have z := w 0 (by decide)
    rw [UInt32.add_zero] at z
    refine ⟨read,?_,ih tail sep⟩
    unfold load32
    rw [z,w 1 (by decide),w 2 (by decide),w 3 (by decide)]
    exact eq

def Scanned (ray : Bool) (args : List W) (xs : List W) (y : Pair) :=
  ∃ x, ReadCall (if ray then pc_rayScan else pc_fieldScan)
    (if ray then app_rayScan else app_fieldScan) (Stream.scan ray) x xs y ∧
    [x 10,x 11,x 12,x 13,x 14,x 15,x 16] = args

theorem At.loop (h : At c pc n r m) (a : Site) (good : a.good = true) (e : pc = a.pc)
    (atPC : c.code a.pc = (Dwell.unpack a.app).head?) {bytes rule} (ray : Bool)
    (target : a.target = if ray then pc_rayScan else pc_fieldScan)
    (file : bytes = if ray then app_rayScan else app_fieldScan)
    (proof : Stream.Checked a.target bytes (Stream.scan ray) rule)
    (inc : Includes (fetch a.target bytes) c.code)
    (samples : Samples c xs) (ptr : r 17 = some (regs c.entry 11))
    (cnt : W) (arg : r 16 = some cnt) (length : cnt.toNat = xs.length)
    (args : List W) (given : ∀ t, Fits (put r 1 (a.pc+4)) t →
      [regs t 10,regs t 11,regs t 12,regs t 13,regs t 14,regs t 15,regs t 16] = args) :
    ∃ y, Scanned ray args xs y ∧
      At c (a.pc+4) (n+(Stream.steps (Stream.scan ray) xs.length+1))
        (after (put r 1 (a.pc+4)) y) m := by
  obtain ⟨s,ran,pos,f,z⟩ := h
  obtain ⟨st,addr,ra,_⟩ := transfer good c.p c.σ c.code s (pos.trans e) atPC
  have u : Fits (put r 1 (a.pc+4)) (entered a s) := update f (d := 1) (by decide) _ _
  have size : (regs (entered a s) 16).toNat = xs.length := by
    rw [u 16 (by decide) _ arg,length]
  have input : Stream.ArrayAt c.p (entered a s).mem (regs (entered a s) 17) xs := by
    rw [u 17 (by decide) _ ptr]
    exact z.stable samples.array samples.apart
  obtain ⟨t,leaf,ret,keep,_⟩ := proof.2 c.p c.σ c.code (entered a s) xs inc rfl addr size input
  have whole : run c.p c.σ c.code (Stream.steps (Stream.scan ray) xs.length+1) s = some t := by
    rw [run,st]; exact leaf
  refine ⟨(regs t 10,regs t 11),⟨regs (entered a s),?_,given _ u⟩,t,Stream.combine ran whole,
    ret.trans ra,?_,?_⟩
  · rw [←target,←file]
    exact ⟨c.p,c.σ,c.code,_,t,inc,rfl,addr,rfl,size,input,leaf,rfl⟩
  · intro j hj v hv
    simp only [after] at hv
    split at hv
    · subst j; exact Option.some.inj hv
    split at hv
    · subst j; exact Option.some.inj hv
    split at hv
    · contradiction
    rename_i no
    have kept : caller (j%32) = false := by simpa [Nat.mod_eq_of_lt hj] using no
    exact (keep.2.2.2 j kept).symm.trans (u j hj _ hv)
  · obtain ⟨mem,tr,rd,_⟩ := keep
    change s.mem = t.mem at mem
    exact ⟨fun i hi => by rw [←mem,z.slots i hi],fun a ha => by rw [←mem,z.outside a ha],
      tr.symm.trans z.trace,rd.symm.trans z.reads⟩

end GlideRV.Bridge
