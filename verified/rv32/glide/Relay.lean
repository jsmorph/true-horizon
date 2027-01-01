import rv32.glide.Held
open P4 GlideRV.Channel
namespace GlideRV.Bridge.Glue
set_option maxHeartbeats 2900000
set_option maxRecDepth 8200

-- A completed sweep is the only external write to the shared pool.
-- Apply its bytes specifically at the private index from the last post.
def replaceSlot (m x : Bytes) : Bytes := fun a =>
  let i := a - slot (load32 m array) (load32 m back)
  if i.toNat < 960 then x i else m a

-- The fixed pool is disjoint from the control words. No two distinct
-- slots overlap. This condition concerns addresses only.
structure Region (base : W) : Prop where
  gap : ∀ i : W, i.toNat < 3 → ∀ off : W, off.toNat < 960 →
    let a := slot base i + off
    ¬a-middle < 4 ∧ ¬a-front < 4 ∧ ¬a-current < 4 ∧ ¬a-back < 4 ∧ ¬a-array < 4
  separate : ∀ i j : W, i.toNat < 3 → j.toNat < 3 → i ≠ j →
    ∀ off : W, off.toNat < 960 → ¬(slot base i + off - slot base j).toNat < 960

-- A sufficient placement condition for a 2,880-byte allocation below
-- the first control word. No particular allocator or allocation is assumed.
theorem low_region (base : W) (room : base.toNat + 2880 ≤ 0x4ff24308) : Region base := by
  have pos (i : W) (hi : i.toNat < 3) :
      (slot base i).toNat = base.toNat + i.toNat*960 := by
    simp only [slot,UInt32.toNat_add,UInt32.toNat_mul,UInt32.reduceToNat]
    rw [Nat.mod_eq_of_lt (show i.toNat*960 < 2^32 by omega),Nat.mod_eq_of_lt (by omega)]
  have loc (i : W) (hi : i.toNat < 3) (off : W) (ho : off.toNat < 960) :
      (slot base i + off).toNat = base.toNat + i.toNat*960 + off.toNat := by
    rw [UInt32.toNat_add,pos i hi,Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro i hi off ho
    simp only [middle,front,current,back,array,UInt32.lt_iff_toNat_lt,
      UInt32.toNat_sub,loc i hi off ho,UInt32.reduceToNat]
    repeat' first | rw [Nat.mod_eq_of_lt (by omega)] | constructor
    all_goals omega
  · intro i j hi hj ne off ho
    have diff : i.toNat ≠ j.toNat := fun h => ne (UInt32.toNat_inj.mp h)
    rw [UInt32.toNat_sub,loc i hi off ho,pos j hj]
    rcases Nat.lt_or_gt_of_ne diff with before|after
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega

structure Control (m : Bytes) (b : Box Bytes) (base : W) : Prop where
  pointer : load32 m array = base
  reader : load32 m front = b.front
  writer : load32 m back = b.back
  tag : load32 m middle = token b

variable {m : Bytes} {base : W} {b : Box Bytes} {p : Platform} {σ : Nat → W} {code : Code}

private theorem undoOffset (a b : W) : a + b - a = b := by rw [UInt32.add_comm,UInt32.add_sub_cancel]

theorem replace_image (x : Bytes) (a : Region base) (ok : Safe b) (c : Control m b base) :
    Control (replaceSlot m x) b base ∧ Resident (replaceSlot m x) b.back x ∧
    ∀ off : W, off.toNat < 960 →
      replaceSlot m x (slot base b.front + off) = m (slot base b.front + off) := by
  have unchanged (loc : W)
      (away : ∀ i : W, i.toNat < 960 → ¬slot base b.back + i - loc < 4) :
      load32 (replaceSlot m x) loc = load32 m loc := by
    have byte (j : W) (hj : j < 4) : replaceSlot m x (loc+j) = m (loc+j) := by
      simp only [replaceSlot,c.pointer,c.writer]
      apply ite_eq_right
      intro inside
      have no := away _ inside
      rw [UInt32.add_comm (slot _ _),UInt32.sub_add_cancel,undoOffset] at no
      exact no hj
    have at0 := byte 0 (by decide)
    rw [UInt32.add_zero] at at0
    rw [load32,load32,at0,byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]
  have ptr := (unchanged array (fun i hi => (a.gap _ ok.producer i hi).2.2.2.2)).trans c.pointer
  refine ⟨⟨ptr,(unchanged front (fun i hi => (a.gap _ ok.producer i hi).2.1)).trans c.reader,
    (unchanged back (fun i hi => (a.gap _ ok.producer i hi).2.2.2.1)).trans c.writer,
    (unchanged middle (fun i hi => (a.gap _ ok.producer i hi).1)).trans c.tag⟩,?_,?_⟩
  · intro i hi
    rw [ptr]
    simp only [replaceSlot,c.pointer,c.writer,undoOffset,ite_eq_left hi]
  · intro i hi
    simp only [replaceSlot,c.pointer,c.writer]
    exact ite_eq_right (a.separate _ _ ok.consumer ok.producer ok.exclusive i hi)

-- The caller sets x11 from its private index. All remaining registers
-- may vary with each invocation. No final token, slot or memory input.
structure Job where
  worker : Bool
  atCall : State
  payload : Bytes

def Job.entry (j : Job) (m : Bytes) :=
  {j.atCall.setX 11 (load32 m back) with mem := replaceSlot m j.payload}

inductive Writes (p : Platform) (σ : Nat → W) (code : Code) : Bytes → List Job → Bytes → Prop where
  | nil {m : Bytes} : Writes p σ code m [] m
  | cons {m n : Bytes} {js : List Job} {j : Job} {t : State} :
    Path p σ code (j.entry m) t →
    t.pc = (postSite j.worker).pc + (if j.worker then 16 else 8) →
    Writes p σ code t.mem js n → Writes p σ code m (j::js) n

theorem producer_step (σ : Nat → W) (reader : Consumer p code) (j : Job)
    (caller : Producer p code j.atCall j.worker)
    (a : Region base) (ok : Safe b) (c : Control m b base) :
    Safe (sent b j.payload) ∧ ∃ t, Path p σ code (j.entry m) t ∧
      t.pc = (postSite j.worker).pc + (if j.worker then 16 else 8) ∧
      Control t.mem (sent b j.payload) base ∧ Pending t.mem (sent b j.payload) ∧
      ∀ i : W, i.toNat < 960 → t.mem (slot base b.front + i) = m (slot base b.front + i) := by
  obtain ⟨before,data,held⟩ := replace_image j.payload a ok c
  have h : Producer p code (j.entry m) j.worker :=
    ⟨caller.window,caller.link,caller.pc,caller.ptr,caller.base,caller.writable,caller.stats⟩
  have apart : Isolated (j.entry m).mem := by
    intro i hi off ho
    have ptr : load32 (j.entry m).mem array = base := before.pointer
    rw [ptr]
    obtain ⟨g,k,l,v,_⟩ := a.gap i hi off ho
    exact ⟨g,k,l,v⟩
  obtain ⟨safe,t,path,pc,pool,front,writer,pending,stable⟩ :=
    post_payload b ok j.payload j.worker h
      (reader.mail (σ:=σ) (u:=entered (postSite j.worker) (j.entry m)) h.ptr)
      c.writer before.tag apart data
  have addr := pool.trans before.pointer
  refine ⟨safe,t,path,pc,⟨addr,front.trans before.reader,writer,pending.token⟩,pending,?_⟩
  intro i hi
  have keep := stable i hi
  have ptr : load32 (j.entry m).mem array = base := before.pointer
  rw [ptr,addr] at keep
  exact keep.trans (held i hi)

theorem overwrite_image (σ : Nat → W) (reader : Consumer p code)
    (a : Region base) (ok : Safe b) (c : Control m b base) (pending : Pending m b)
    (js : List Job) (inputs : ∀ j ∈ js, Producer p code j.atCall j.worker) :
    let out := posts b (js.map Job.payload)
    ∃ n, Writes p σ code m js n ∧ Control n out base ∧ Pending n out ∧
      ∀ i : W, i.toNat < 960 → n (slot base b.front + i) = m (slot base b.front + i) := by
  induction js generalizing b m with
  | nil => exact ⟨m,.nil,c,pending,fun _ _ => rfl⟩
  | cons j js ih =>
    obtain ⟨safe,t,run,pc,control,latest,old⟩ :=
      producer_step σ reader j (inputs j (by simp)) a ok c
    obtain ⟨n,rest,last,resident,keep⟩ :=
      ih safe control latest (fun k hk => inputs k (List.mem_cons_of_mem _ hk))
    exact ⟨n,.cons run pc rest,last,resident,fun i hi => (keep i hi).trans (old i hi)⟩

-- The reader can be descheduled after acquisition as well. Construct
-- the later shared image and derive Kept for either packet entry.
theorem retain_image (σ : Nat → W) (reader : Consumer p code)
    (a : Region base) (ok : Safe b) (c : Control m b base)
    (addr : load32 m current = slot base b.front)
    (js : List Job) (inputs : ∀ j ∈ js, Producer p code j.atCall j.worker) :
    ∃ n, Writes p σ code m js n ∧ Control n (posts b (js.map Job.payload)) base ∧
      ∀ s : State, Kept m {s with mem := n} := by
  cases js with
  | nil => exact ⟨m,.nil,c,fun _ _ _ => rfl⟩
  | cons j js =>
    obtain ⟨safe,t,run,pc,control,latest,old⟩ :=
      producer_step σ reader j (inputs j (by simp)) a ok c
    obtain ⟨n,rest,last,_,keep⟩ := overwrite_image σ reader a safe control latest js
      (fun k hk => inputs k (List.mem_cons_of_mem _ hk))
    refine ⟨n,.cons run pc rest,last,?_⟩
    intro s i hi
    rw [addr]
    exact (keep i hi).trans (old i hi)

-- One complete post before the poll, then any finite number (including
-- zero) while the consumer is paused at AMOSWAP. No hypothesis about
-- the pending token or bytes at the point of resumption is necessary.
theorem relay_image (σ : Nat → W) (reader : Consumer p code)
    (a : Region base) (ok : Safe b) (c : Control m b base)
    (s : State) (pc : s.pc = Reader.site.pc-8) (global : regs s 3 = gp)
    (first : Job) (ready : Producer p code first.atCall first.worker)
    (js : List Job) (inputs : ∀ j ∈ js, Producer p code j.atCall j.worker) :
    ∃ t u n v,
      Path p σ code (first.entry m) t ∧
      t.pc = (postSite first.worker).pc + (if first.worker then 16 else 8) ∧
      Path p σ code {s with mem := t.mem} u ∧ u.pc = Take.pc+12 ∧ u.mem = t.mem ∧
      Writes p σ code u.mem js n ∧
      (∀ i : W, i.toNat < 960 → n (slot base b.front + i) = m (slot base b.front + i)) ∧
      Path p σ code {u with mem := n} v ∧ v.pc = Reader.site.pc+42 ∧
      Control v.mem (taken (posts (sent b first.payload) (js.map Job.payload))) base ∧
      load32 v.mem current = slot base (taken (posts (sent b first.payload) (js.map Job.payload))).front ∧
      Held v.mem (taken (posts (sent b first.payload) (js.map Job.payload)))
        ((js.map Job.payload).getLast?.getD first.payload) := by
  obtain ⟨safe,t,run,stop,control,pending,stable⟩ :=
    producer_step σ reader first ready a ok c
  obtain ⟨u,poll,atPC,clean,resume⟩ :=
    exchange_image (s:={s with mem := t.mem}) σ _ safe rfl reader pc global
      control.reader control.tag
  change u.mem = t.mem at clean
  obtain ⟨n,writes,controls,latest,keep⟩ :=
    overwrite_image σ reader a safe control pending js inputs
  obtain ⟨v,finish,done,ptr,writer,addr,held⟩ := resume _ n latest
  rw [(publish_rule b ok first.payload).2.2.2.2] at held
  rw [controls.pointer] at addr
  exact ⟨t,u,n,v,run,stop,poll,atPC,clean,clean.symm ▸ writes,
    fun i hi => (keep i hi).trans (stable i hi),finish,done,
    ⟨ptr.trans controls.pointer,held.front,writer.trans controls.writer,held.token⟩,addr,held⟩
end GlideRV.Bridge.Glue
