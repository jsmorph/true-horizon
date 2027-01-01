import rv32.glide.Ports
import rv32.glide.RankRun
open P4
namespace GlideRV.Bridge.Fill
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

def context (p : Platform) (σ : Nat → W) (code : Code) (s : State) : Context :=
  ⟨p,σ,code,s,10,74,24⟩

-- The caller's frame includes the four stack slots written by horizon_rank.
def offset (i : Nat) := if i < 6 then 78+i else 74+(i-6)
def stack (s : State) : W := regs s 2 + 4294967216

variable {p : Platform} {σ : Nat → W} {code : Code} {s : State}
theorem relocation : (site Rank.address).good = true := by decide +kernel

theorem subframe {u : State} (sp : regs u 2 = stack s) (arg : regs u 10 = stack s)
    (i : Nat) (hi : i < 10) :
    (Rank.context p σ code u).slot i = (context p σ code s).slot (offset i) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
    i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Context.slot,Rank.context,context,offset,sp,arg,stack,UInt32.add_assoc] <;> rfl

-- Rank inputs, outputs and the call entry are recovered from the run.
structure Invocation (c : Context) (score surface length fav value key : W) where
  s : State
  program : Rank.Installed c.code
  entry : s.pc = Rank.address
  address : Address s
  layout : Layout (Rank.context c.p c.σ c.code s)
  record : Rank.Record (Rank.context c.p c.σ c.code s).input
  t : State
  ran : Rank.Returned (Rank.context c.p c.σ c.code s) Rank.steps record t
  args : let q := Rank.context c.p c.σ c.code s
         q.input 0 = score ∧ q.input 1 = surface ∧ q.input 2 = length ∧ q.input 3 = fav
  out : record.value.1 = value ∧ record.score.1 = key

def surviving (r : Known) : Known := fun j => if caller j || j == 1 then none else r j

private theorem outputs {q : Context} {r : Rank.Record q.input} {t : State}
    (done : Rank.Returned q Rank.steps r t) :
    r.value.1 = load32 t.mem (q.slot 4) ∧ r.score.1 = load32 t.mem (q.slot 5) := by
  exact ⟨Option.some.inj (congrArg (fun l : List W => l[4]?) done.saved.symm),
         Option.some.inj (congrArg (fun l : List W => l[5]?) done.saved.symm)⟩

private theorem byte_gap (p q k : W) (hk : k < 4) (f1 : p.toNat+4 ≤ 2^32)
    (f2 : q.toNat+4 ≤ 2^32) (sep : p.toNat+4 ≤ q.toNat ∨ q.toNat+4 ≤ p.toNat) :
    ¬ p + k - q < 4 := by
  simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_add,UInt32.toNat_sub,UInt32.reduceToNat] at hk ⊢
  omega

private theorem small (i : Nat) (hi : i < 10) : offset i < 98 := by
  unfold offset;split <;> omega

private theorem unique (i j : Nat) (hi : i < 10) (hj : j < 10) (ne : i ≠ j) :
    offset i ≠ offset j := by
  unfold offset
  split <;> split <;> omega

private theorem sub_layout {c q : Context} (size : c.size = 98) (qn : q.size = 10)
    (platform : q.p = c.p) (layout : Layout c) (sub : ∀ i, i < 10 → q.slot i = c.slot (offset i)) : Layout q := by
  constructor
  · intro j hj
    rw [qn] at hj
    rw [sub j hj,platform]
    exact layout.normal _ (size.symm ▸ small j hj)
  · intro i j hi hj ne
    rw [qn] at hi hj
    rw [sub i hi,sub j hj]
    exact layout.apart _ _ (size.symm ▸ small i hi) (size.symm ▸ small j hj) (unique _ _ hi hj ne)

private theorem kept {c q : Context} {t : State} {m : Regs} {r : Rank.Record q.input}
    (size : c.size = 98) (qn : q.size = 10)
    (layout : Layout c) (sub : ∀ i, i < 10 → q.slot i = c.slot (offset i))
    (done : Rank.Returned q Rank.steps r t)
    (before : ∀ i, i < c.size → load32 q.entry.mem (c.slot i) = m i)
    (j : Nat) (hj : j < c.size) (outside : ¬ (74 ≤ j ∧ j < 84)) :
    load32 t.mem (c.slot j) = m j := by
  have keep (k : W) (hk : k < 4) : t.mem (c.slot j+k) = q.entry.mem (c.slot j+k) := by
    apply done.outside
    intro i hi
    rw [qn] at hi
    rw [sub i hi]
    have oi : 74 ≤ offset i ∧ offset i < 84 := by
      unfold offset;split <;> omega
    have h : offset i < c.size := by omega
    exact byte_gap _ _ k hk (layout.normal j hj).2.2.2 (layout.normal _ h).2.2.2
      (layout.apart j _ hj h (by omega))
  have zero := keep 0 (by decide)
  rw [UInt32.add_zero] at zero
  rw [←before _ hj,load32,load32,zero,keep 1 (by decide),keep 2 (by decide),keep 3 (by decide)]

private theorem call_run {a u t : State} {k}
    (st : step p σ code a = some u) (h : run p σ code k u = some t) :
    run p σ code (k+1) a = some t := by rw [run,st];exact h

theorem rank_call {n r m} (inc : Installed code) (program : Rank.Installed code)
    (layout : Layout (context p σ code s))
    (h : At (context p σ code s) (pc+300) n r m)
    (ptr : r 2 = some (stack s)) (arg : r 10 = some (stack s)) :
    let c := context p σ code s
    ∃ w : Regs,
      At c (pc+304) (n+(Rank.steps+1)) (surviving r) w ∧
      (∀ j, j < 74 ∨ 84 ≤ j → w j = m j) ∧
      Nonempty (Invocation c (m 78) (m 79) (m 80) (m 81) (w 82) (w 83)) := by
  let c := context p σ code s
  obtain ⟨a,ran,pos,f,z⟩ := h
  let loc := site Rank.address
  obtain ⟨st,ra,link,_⟩ := transfer relocation p σ code a pos (linked inc Rank.address)
  let u := entered loc a
  have fit : Fits (put r 1 (loc.pc+4)) u := update f (d := 1) (by decide) _ _
  have sub := subframe (p := p) (σ := σ) (code := code) (s := s) (u := u)
    (fit 2 (by decide) _ ptr) (fit 10 (by decide) _ arg)
  let q := Rank.context p σ code u
  have mapped : Layout q := sub_layout (c := c) (q := q) rfl rfl rfl layout sub
  have input (i : Nat) (hi : i < 6) : q.input i = m (78+i) := by
    rw [Context.input,sub i (by omega)]
    exact (z.slots _ (small i (by omega))).trans (by rw [offset,ite_eq_left hi])
  obtain ⟨a',t,done⟩ := Rank.rank_image p σ code u program rfl ra mapped
  let w : Regs := fun j => if 74 ≤ j ∧ j < 84 then load32 t.mem (c.slot j) else m j
  have val (j : Nat) (hj : j < c.size) : load32 t.mem (c.slot j) = w j := by
    unfold w
    split
    · rfl
    rename_i outside
    exact kept (c := c) (q := q) (m := m) rfl rfl layout sub done z.slots j hj outside
  have whole : run p σ code (Rank.steps+1) a = some t := call_run st done.ran
  refine ⟨w,⟨t,Stream.combine ran whole,done.pc.trans link,?_,val,?_,
    done.trace.trans z.trace,done.reads.trans z.reads⟩,?_,?_⟩
  · intro i hi v hv
    simp only [surviving,Bool.or_eq_true,beq_iff_eq] at hv
    split at hv
    · contradiction
    rename_i no
    have keep : caller i = false := by cases e : caller i with
      | false => rfl
      | true => exact False.elim (no (.inl e))
    rw [done.preserved i hi keep]
    exact fit i hi _ (by simp [put,show i ≠ 1 from fun h => no (.inr h),hv])
  · intro x hx
    refine (done.outside x ?_).trans (z.outside x hx)
    intro j hj
    rw [sub j hj]
    exact hx _ (small j hj)
  · intro j hj
    unfold w
    rw [ite_eq_right (by omega)]
  · obtain ⟨lo,hi⟩ := outputs done
    have low : a'.value.1 = w 82 :=
      lo.trans (congrArg (load32 t.mem) (sub 4 (by decide)))
    have high : a'.score.1 = w 83 :=
      hi.trans (congrArg (load32 t.mem) (sub 5 (by decide)))
    exact ⟨Invocation.mk u program rfl ra mapped a' t done
      ⟨input 0 (by decide),input 1 (by decide),input 2 (by decide),input 3 (by decide)⟩
      ⟨low,high⟩⟩
end GlideRV.Bridge.Fill
