import rv32.glide.Ends
import rv32.glide.Rows
open P4
namespace GlideRV.Bridge.Fill
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable {p : Platform} {σ : Nat → W} {code : Code} {s : State}

def rendered (m : Regs) (i : Nat) : List Cell → Regs
  | [] => m
  | x::xs => rendered (store m i x) (i+1) xs

def settled (id : W) (a : W) (i : Nat) : List Cell → W
  | [] => a
  | x::xs => settled id (pick a i x id) (i+1) xs

theorem settled_bound (id a : W) (i : Nat) (ys : List Cell) (ha : a.toNat ≤ i) :
    (settled id a i ys).toNat ≤ i + ys.length := by
  induction ys generalizing i a with
  | nil => simp [settled,ha]
  | cons x xs ih =>
    have le : (pick a i x id).toNat ≤ i+1 := by
      unfold pick
      split
      · simp only [UInt32.toNat_ofNat']; exact Nat.mod_le _ _
      · omega
    have step := ih _ _ le
    rw [settled,List.length_cons]
    omega

inductive Sequence (c : Context) : List Row → List Cell → Prop where
  | nil : Sequence c [] []
  | cons {x y xs ys} : Classified c x y → Sequence c xs ys → Sequence c (x::xs) (y::ys)

theorem Sequence.size {c xs ys} (h : Sequence c xs ys) : ys.length = xs.length := by
  induction h <;> simp_all

theorem render_agreed {m w : Regs} (h : agreed m w) (i : Nat) (ys : List Cell) :
    agreed (rendered m i ys) (rendered w i ys) := by
  induction ys generalizing i m w with
  | nil => exact h
  | cons x xs ih => exact ih (store_agreed h i x) (i+1)

-- Later writes affect only the four live columns at the corresponding index.
theorem untouched (m : Regs) (i j : Nat) (ys : List Cell) (cap : i+ys.length ≤ 12)
    (outside : j < 6+i ∨ (18 ≤ j ∧ j < 19+i) ∨ (31 ≤ j ∧ j < 37+i) ∨
      (49 ≤ j ∧ j < 62+i) ∨ 74 ≤ j) : rendered m i ys j = m j := by
  induction ys generalizing m i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at cap
    rw [rendered,ih _ _ (by omega) (by omega)]
    simp only [store,save]
    repeat' first | rfl | rw [ite_eq_right (by omega)]

def Fields (m : Regs) (j : Nat) (x : Cell) :=
  m (6+j) = x.raw ∧ m (19+j) = x.id ∧ m (37+j) = x.margin ∧ m (62+j) = x.key

theorem columns (m : Regs) (i j : Nat) (ys : List Cell) (cap : i+ys.length ≤ 12)
    (y : Cell) (atRow : ys[j]? = some y) : Fields (rendered m i ys) (i+j) y := by
  induction ys generalizing i j m with
  | nil => simp at atRow
  | cons x xs ih =>
    rw [List.length_cons] at cap
    cases j with
    | succ j =>
      rw [rendered,show i+j.succ = i+1+j by omega]
      exact ih _ _ _ (by omega) (by simpa using atRow)
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atRow
      subst x
      have kept (j) (hj : j = 6+i ∨ j = 19+i ∨ j = 37+i ∨ j = 62+i) :=
        untouched (store m i y) (i+1) j xs (by omega) (by omega)
      simp only [Fields,Nat.add_zero,rendered,kept _ (.inl rfl),kept _ (.inr (.inl rfl)),
        kept _ (.inr (.inr (.inl rfl))),kept _ (.inr (.inr (.inr rfl)))]
      simp (disch := omega) [store,save]

theorem loop_image {i k : Nat} {n mine prior : W} {m : Regs}
    (inc : Installed code) (program : Rank.Installed code) (l : Layout (context p σ code s))
    (xs : List Row) (get : ∀ j x, xs[j]? = some x → Packed (context p σ code s) (i+j) x)
    (cap : n.toNat ≤ 12) (len : i+xs.length = n.toNat)
    (h : At (context p σ code s) (pc+136) k (live (context p σ code s) n i mine prior) m) :
    let c := context p σ code s
    ∃ (ys : List Cell) (w : Regs) (k' : Nat), Sequence c xs ys ∧
      At c (pc+136) k' (live c n n.toNat (settled (regs s 13) mine i ys)
        (settled (regs s 14) prior i ys)) w ∧ agreed (rendered m i ys) w := by
  induction xs generalizing i k mine prior m with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst i
    exact ⟨[],m,k,.nil,h,fun _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at len
    have small : i < 12 := by omega
    have ne : UInt32.ofNat i ≠ n := by
      intro eq
      have a := congrArg UInt32.toNat eq
      simp only [UInt32.toNat_ofNat',Nat.mod_eq_of_lt (show i < 2^32 by omega)] at a
      omega
    obtain ⟨y,w,k',cls,step,agree⟩ := row_image inc program l x (get 0 x rfl) small ne h
    have more (j : Nat) (a : Row) (ha : xs[j]? = some a) := get (j+1) a (by simpa using ha)
    obtain ⟨ys,out,t,seq,done,keep⟩ := ih (i := i+1)
      (fun j a ha => by rw [show i+1+j = i+(j+1) by omega];exact more j a ha) (by omega) step
    exact ⟨y::ys,out,t,.cons cls seq,done,fun j hj =>
      (keep j hj).trans (render_agreed agree (i+1) ys j hj)⟩

structure Built (c : Context) (xs : List Row) (ys : List Cell) (t : State) (w : Regs) : Prop where
  sequence : Sequence c xs ys
  mem : Memory c w t
  count : (w 0).toNat = ys.length
  mine : w 1 = settled (regs c.entry 13) 0 0 ys
  prior : w 2 = settled (regs c.entry 14) 0 0 ys
  since : w 3 = regs c.entry 15
  now : w 4 = regs c.entry 16
  absent : w 5 = 0 ∧ w 18 = 65535 ∧ w 36 = 0
  rows : ∀ j y, ys[j]? = some y → Fields w j y
  watch : ∀ j, 49 ≤ j → j < 62 → w j = c.input j

theorem fill_image (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (inc : Installed code) (program : Rank.Installed code) (entry : s.pc = pc) (ra : Address s)
    (layout : Layout (context p σ code s)) (n : W) (xs : List Row)
    (pub : Published (context p σ code s) n xs) :
    let c := context p σ code s
    ∃ (ys : List Cell) (w : Regs) (k : Nat) (t : State), run p σ code k s = some t ∧
      t.pc = s.x 1 ∧ Built c xs ys t w ∧
      ∀ j, j < 32 → caller j = false → regs t j = regs s j := by
  let c := context p σ code s
  obtain ⟨m,h,frame,seed,watch⟩ := setup inc entry layout n pub.header
  have size : (count n).toNat = xs.length := (count_rule n).trans pub.size.symm
  obtain ⟨ys,w,k,seq,done,keep⟩ := loop_image inc program layout xs
    (fun j x hj => by rw [Nat.zero_add];exact pub.fields j x hj)
    (by rw [size]; exact pub.bound) (by rw [Nat.zero_add,size]) h
  have cap : 0+ys.length ≤ 12 := by rw [Nat.zero_add,seq.size];exact pub.bound
  have preserved := frame.preserve (w := w) (fun j hj =>
    (keep j (.inr hj)).trans (untouched m 0 j ys cap (by omega)))
  obtain ⟨t,run,ret,memory,saved⟩ := finish inc ra layout preserved (by simp) done
  have header (j : Nat) (hj : j < 6 ∨ j = 18 ∨ j = 36 ∨ (49 ≤ j ∧ j < 62)) :
      w j = m j := (keep j (by omega)).trans (untouched m 0 j ys cap (by omega))
  refine ⟨ys,_,_,t,run,ret,⟨seq,memory,?_,rfl,rfl,?_,?_,?_,?_,?_⟩,saved⟩
  · change (w 0).toNat = _
    rw [header 0 (by decide),seed.size,size,seq.size]
  · exact (header 3 (by decide)).trans seed.since
  · exact (header 4 (by decide)).trans seed.time
  · exact ⟨(header 5 (by decide)).trans seed.raw,(header 18 (by decide)).trans seed.id,
      (header 36 (by decide)).trans seed.score⟩
  · intro j y hy
    have lt := List.getElem?_eq_some_iff.mp hy
    have lt' := lt.choose
    have col := columns m 0 j ys cap y hy
    rw [Nat.zero_add] at col
    simp only [Fields,donePacket,save]
    simp (disch := omega) only [ite_eq_right,keep (6+j) (by omega),keep (19+j) (by omega),keep (37+j) (by omega),keep (62+j) (by omega)]
    exact col
  · intro j lo hi
    simp (disch := omega) only [donePacket,save,ite_eq_right]
    exact (header j (by omega)).trans (watch j lo hi)
end GlideRV.Bridge.Fill
