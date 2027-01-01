import rv32.Memory
import rv32.glide.Sites
import rv32.glide.Flight

/- A sequence of compiler instructions and verified procedure calls in ONE
   execution. Unknown scratch registers cannot be used as operands. -/
open P4
namespace GlideRV.Bridge
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

structure Context where
  p : Platform
  σ : Nat → W
  code : Code
  entry : State
  baseReg : Nat
  words : Nat
  frame : Nat

def Context.slot (c : Context) (i : Nat) : W :=
  if i < c.words then regs c.entry c.baseReg + UInt32.ofNat (4*i)
  else regs c.entry 2 + sext 12 (4096-4*c.frame) + UInt32.ofNat (4*(i-c.words))
def Context.size (c : Context) := c.words+c.frame
def Context.input (c : Context) (i : Nat) := load32 c.entry.mem (c.slot i)

structure Layout (c : Context) : Prop where
  normal : ∀ i, i < c.size → c.slot i % 4 = 0 ∧ c.p.device (c.slot i) = false ∧
    c.p.mapped (c.slot i) 4 = true ∧ (c.slot i).toNat+4 ≤ 2^32
  apart : ∀ i j, i < c.size → j < c.size → i ≠ j →
    (c.slot i).toNat+4 ≤ (c.slot j).toNat ∨ (c.slot j).toNat+4 ≤ (c.slot i).toNat

abbrev Known := Nat → Option W
def put (r : Known) (d : Nat) (v : W) : Known := fun j => if j = d then some v else r j
def save (m : Regs) (i : Nat) (v : W) : Regs := fun j => if j = i then v else m j
def Fits (r : Known) (s : State) :=
  ∀ j, j < 32 → ∀ v, r j = some v → regs s j = v

structure Memory (c : Context) (m : Regs) (s : State) : Prop where
  slots : ∀ i, i < c.size → load32 s.mem (c.slot i) = m i
  outside : ∀ a : W, (∀ i, i < c.size → ¬ a-c.slot i < 4) → s.mem a = c.entry.mem a
  trace : s.trace = c.entry.trace
  reads : s.reads = c.entry.reads

def At (c : Context) (pc : W) (n : Nat) (r : Known) (m : Regs) :=
  ∃ s, run c.p c.σ c.code n c.entry = some s ∧ s.pc = pc ∧ Fits r s ∧ Memory c m s

variable {c : Context} {pc : W} {n : Nat} {r : Known} {m : Regs}

theorem start (h : c.entry.pc = pc) :
    At c pc 0 (fun j => some (regs c.entry j)) c.input :=
  ⟨_,rfl,h,fun _ _ _ e => Option.some.inj e,fun _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩

theorem update {s : State} (f : Fits r s) {d : Nat} (hd : 0 < d ∧ d < 32) (v : W) (pc : W) :
    Fits (put r d v) {s.setX (reg d) v with pc := pc} := by
  intro j hj w hw
  simp only [put] at hw
  have h := Nat.mod_eq_of_lt hd.2
  have h' := Nat.mod_eq_of_lt hj
  simp only [regs,State.setX,State.x,reg,field,h,h',Nat.ne_of_gt hd.1]
  split at hw
  · subst j
    simp [Nat.ne_of_gt hd.1,Option.some.inj hw,Nat.sub_add_cancel hd.1]
  · rename_i ne
    have z := f j hj w hw
    simp only [regs,State.x,reg,field,h'] at z
    split
    · rename_i hj0; simpa [hj0] using z
    · rename_i hj0; simpa [hj0, Nat.sub_add_cancel (show 1 ≤ j by omega),ne] using z

theorem advance {s t : State} (ran : run c.p c.σ c.code n c.entry = some s)
    (st : step c.p c.σ c.code s = some t) : run c.p c.σ c.code (n+1) c.entry = some t :=
  Stream.combine ran (by rw [run,st];rfl)

theorem At.assign (h : At c pc n r m) {i : Instr} (d : Nat) (v : W)
    (found : (c.code pc).bind decode = some i) (hd : 0 < d ∧ d < 32)
    (computation : ∀ s, Fits r s → Memory c m s →
      exec c.p c.σ i s = some {s.setX (reg d) v with pc := s.pc+4}) :
    At c (pc+4) (n+1) (put r d v) m := by
  obtain ⟨s,ran,rfl,f,z⟩ := h
  refine ⟨_,advance ran ((one found).trans (computation s f z)),rfl,update f hd v _,?_⟩
  simp only [State.setX,reg,field,Nat.mod_eq_of_lt hd.2,Nat.ne_of_gt hd.1,↓reduceIte]
  exact ⟨z.slots,z.outside,z.trace,z.reads⟩

inductive ALU where
  | addi | lui | add | mul | sub | andi | slli | srli | sltu | sltiu | band | ori
def ALU.inst (op : ALU) (d a b k : Nat) : Instr :=
  match op with
  | .addi => .addi (reg d) (reg a) (field 4096 k)
  | .lui => .lui (reg d) (field 1048576 k)
  | .add => .add (reg d) (reg a) (reg b)
  | .mul => .mul (reg d) (reg a) (reg b)
  | .sub => .sub (reg d) (reg a) (reg b)
  | .sltu => .sltu (reg d) (reg a) (reg b)
  | .sltiu => .sltiu (reg d) (reg a) (field 4096 k)
  | .band => .and (reg d) (reg a) (reg b)
  | .ori => .ori (reg d) (reg a) (field 4096 k)
  | .andi => .andi (reg d) (reg a) (field 4096 k)
  | .slli => .slli (reg d) (reg a) (reg k)
  | .srli => .srli (reg d) (reg a) (reg k)

def ALU.value (op : ALU) (x y : W) (k : Nat) : W :=
  match op with
  | .addi => if k = 0 then x else x + sext 12 (k%4096)
  | .lui => UInt32.ofNat (k%1048576*4096)
  | .add => x+y
  | .mul => x*y
  | .sub => x-y
  | .sltu => bit x y
  | .sltiu => bit x (sext 12 (k%4096))
  | .band => x &&& y
  | .ori => x ||| sext 12 (k%4096)
  | .andi => x &&& sext 12 (k%4096)
  | .slli => x <<< UInt32.ofNat (k%32)
  | .srli => x >>> UInt32.ofNat (k%32)

theorem At.alu (h : At c pc n r m) (op : ALU) (d a b k : Nat) (x y : W)
    (found : (c.code pc).bind decode = some (op.inst d a b k))
    (bounds : (0 < d ∧ d < 32) ∧ a < 32 ∧ b < 32)
    (hx : r a = some x) (hy : r b = some y) :
    At c (pc+4) (n+1) (put r d (op.value x y k)) m := by
  apply h.assign d _ found bounds.1
  intro s f _
  have ex : s.x (reg a) = x := f a bounds.2.1 _ hx
  have ey : s.x (reg b) = y := f b bounds.2.2 _ hy
  cases op <;> simp only [ALU.inst,exec,ALU.value,ex,ey,flag,bit,decide_eq_true_eq]
  · split
    · subst k
      rw [show sext 12 (field 4096 0).val = 0 from rfl,UInt32.add_zero]
    · rfl
  all_goals rfl

theorem At.read (h : At c pc n r m) (l : Layout c) (d a k i : Nat) (x : W)
    (found : (c.code pc).bind decode = some (.lw (reg d) (reg a) (field 4096 k)))
    (bounds : (0 < d ∧ d < 32) ∧ a < 32 ∧ i < c.size)
    (hx : r a = some x) (eq : x + sext 12 (k%4096) = c.slot i) :
    At c (pc+4) (n+1) (put r d (m i)) m := by
  apply h.assign d _ found bounds.1
  intro s f z
  have ex : s.x (reg a) = x := f a bounds.2.1 _ hx
  obtain ⟨al,dev,ok,_⟩ := l.normal i bounds.2.2
  simp only [exec,loadWord,ex,show (field 4096 k).val = k%4096 from rfl,eq,al,dev,ok,
    z.slots i bounds.2.2,ne_eq,not_true_eq_false,Bool.false_eq_true,↓reduceIte]
  rfl

theorem At.write (h : At c pc n r m) (l : Layout c) (a b k i : Nat) (x y : W)
    (found : (c.code pc).bind decode = some (.sw (reg b) (reg a) (field 128 (k/32)) (reg k)))
    (bounds : a < 32 ∧ b < 32 ∧ i < c.size)
    (hx : r a = some x) (hy : r b = some y)
    (eq : x + sext 12 ((k/32)%128*32+k%32) = c.slot i) :
    At c (pc+4) (n+1) r (save m i y) := by
  obtain ⟨s,ran,rfl,f,z⟩ := h
  have ex : s.x (reg a) = x := f a bounds.1 _ hx
  have ey : s.x (reg b) = y := f b bounds.2.1 _ hy
  obtain ⟨al,dev,ok,fit⟩ := l.normal i bounds.2.2
  have st : step c.p c.σ c.code s =
      some {s with mem := store32 s.mem (c.slot i) y, pc := s.pc+4} := by
    rw [one found]
    simp only [exec,storeWord,ex,ey,show (field 128 (k/32)).val = k/32%128 from rfl,
      show (reg k).val = k%32 from rfl,eq,al,dev,ok,ne_eq,not_true_eq_false,
      Bool.false_eq_true,↓reduceIte]
    rfl
  refine ⟨_,advance ran st,rfl,f,?_,?_,z.trace,z.reads⟩
  · intro j hj
    unfold save
    split
    · subst j; exact Dwell.load_same s.mem (c.slot i) y
    · rename_i ne
      exact (Dwell.load_other fit (l.normal j hj).2.2.2
        (l.apart i j bounds.2.2 hj (Ne.symm ne)) s.mem y).trans (z.slots j hj)
  · intro a ha
    simp only [store32,ha i bounds.2.2,↓reduceIte,z.outside a ha]

theorem At.jump (h : At c pc n r m) (a : Site) (good : a.good = true) (e : pc = a.pc)
    (atPC : c.code a.pc = (Dwell.unpack a.app).head?) :
    At c a.target (n+1) (put r 1 (a.pc+4)) m := by
  obtain ⟨s,ran,pos,f,z⟩ := h
  have st := (transfer good c.p c.σ c.code s (pos.trans e) atPC).1
  exact ⟨_,advance ran st,rfl,update f (d := 1) (by decide) _ _,z.slots,z.outside,z.trace,z.reads⟩

def after (r : Known) (y : Pair) : Known := fun j =>
  if j = 10 then some y.1 else if j = 11 then some y.2 else if caller j then none else r j

def Arguments (r : Known) (args : List W) := ∀ s, Fits r s →
  [regs s 10,regs s 11,regs s 12,regs s 13,regs s 14,regs s 15,regs s 16].take args.length = args

theorem At.call (h : At c pc n r m) (a : Site) (good : a.good = true) (e : pc = a.pc)
    (atPC : c.code a.pc = (Dwell.unpack a.app).head?) {bytes ops rule}
    (proof : Verified a.target bytes ops rule) (inc : Includes (fetch a.target bytes) c.code)
    (args : List W) (given : Arguments (put r 1 (a.pc+4)) args) :
    ∃ y, On a.target bytes ops args y ∧
      At c (a.pc+4) (n+(ops.length+2)) (after (put r 1 (a.pc+4)) y) m := by
  obtain ⟨s,ran,pos,f,z⟩ := h
  obtain ⟨st,addr,ra,_⟩ := transfer good c.p c.σ c.code s (pos.trans e) atPC
  obtain ⟨t,leaf,ret,keep,_⟩ := proof.2 c.p c.σ c.code (entered a s) inc rfl addr
  have u : Fits (put r 1 (a.pc+4)) (entered a s) := update f (d := 1) (by decide) _ _
  have whole : run c.p c.σ c.code (ops.length+2) s = some t := by rw [run,st]; exact leaf
  refine ⟨(regs t 10,regs t 11),⟨regs (entered a s),⟨c.p,c.σ,c.code,_,t,inc,
    rfl,addr,rfl,leaf,rfl⟩,given _ u⟩,t,Stream.combine ran whole,ret.trans ra,?_,?_⟩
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

private theorem bind_eq {w : W} {y : Option W} (f : W → Option Instr) {i} (e : y = some w) (h : f w = some i) : y.bind f = some i := by rw [e]; exact h

theorem decodeAt {base bytes code pc w i} (inc : Includes (fetch base bytes) code)
    (word : fetch base bytes pc = some w) (ok : decode w = some i) :
    (code pc).bind decode = some i := bind_eq decode (inc _ _ word) ok

theorem At.finish (h : At c pc n r m) (addr : Address c.entry)
    (found : (c.code pc).bind decode = some ret) (ra : r 1 = some (regs c.entry 1)) :
    At c (c.entry.x 1) (n+1) r m := by
  obtain ⟨s,ran,rfl,f,z⟩ := h
  have retaddr : s.x 1 = c.entry.x 1 := f 1 (by decide) _ ra
  have st : step c.p c.σ c.code s = some {s with pc := c.entry.x 1} := by
    rw [one found]
    simp only [ret,exec,P4.jump,show sext 12 (0 : Fin 4096).val = 0 from rfl,UInt32.add_zero,
      retaddr,addr.1,addr.2,↓reduceIte]
    rfl
  exact ⟨_,advance ran st,rfl,f,z.slots,z.outside,z.trace,z.reads⟩

end GlideRV.Bridge
