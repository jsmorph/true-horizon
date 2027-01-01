import rv32.glide.Origin
open P4
namespace GlideRV.Bridge.Fill
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

variable {p : Platform} {σ : Nat → W} {code : Code} {s u t : State}
    {xs : List Row} {ys : List Cell} {os : List (Option Offer)} {w : Regs}

-- A condition only on addresses, independent of the data or accepted count.
def Clearance (c : Context) :=
  ∀ j : Nat, j < 12 → ∀ k : W, k < 4 → ∀ i, i < c.size →
    ¬ (regs c.entry 11 + UInt32.ofNat (4*j))+k-c.slot i < 4

private theorem stream (c : Context) (a : W) (keys : List W)
    (read : ∀ j y, keys[j]? = some y →
      let pos := a + UInt32.ofNat (4*j)
      Stream.Readable c.p pos ∧ load32 c.entry.mem pos = y ∧
      ∀ k : W, k < 4 → ∀ i, i < c.size → ¬ pos+k-c.slot i < 4) :
    Stream.ArrayAt c.p c.entry.mem a keys ∧ Separate c a keys := by
  induction keys generalizing a with
  | nil => exact ⟨trivial,trivial⟩
  | cons x keys ih =>
    have first := read 0 x rfl
    simp only [Nat.mul_zero,show UInt32.ofNat 0 = 0 from rfl,UInt32.add_zero] at first
    have rest := ih (a+4) (by
      intro j y hy
      have e : a + UInt32.ofNat (4*(j+1)) = a+4+UInt32.ofNat (4*j) := by
        rw [show 4*(j+1) = 4+4*j by omega,UInt32.ofNat_add,UInt32.add_assoc];rfl
      have atJ := read (j+1) y (by simpa using hy)
      rw [e] at atJ
      exact atJ)
    exact ⟨⟨first.1,first.2.1,rest.1⟩,first.2.2,rest.2⟩

structure Supplied (q : Context) (ys : List Cell) (os : List (Option Offer)) : Prop where
  keys : Choose.Keys q (ys.map Cell.key)
  table : Choose.Table q.input (ys.map Cell.key) os
  codes : ∀ x : W, x.toNat ≤ (ys.map Cell.key).length →
    q.input (36+x.toNat) = codeAt (ys.map Cell.margin) x

theorem supply_image (done : Built (context p σ code s) xs ys t w)
    (matches' : Represents (context p σ code s) xs ys os)
    (cap : xs.length ≤ 12) (layout : Layout (context p σ code s))
    (mem : u.mem = t.mem) (base : regs u 10 = regs s 10) (keys : regs u 11 = regs s 10 + 248)
    (away : Clearance (Choose.context p σ code u)) :
    let q := Choose.context p σ code u
    Supplied q ys os ∧ q.input 1 = settled (regs s 13) 0 0 ys ∧
      q.input 2 = settled (regs s 14) 0 0 ys ∧ q.input 3 = regs s 15 ∧ q.input 4 = regs s 16 := by
  let c := context p σ code s
  let q := Choose.context p σ code u
  have bound : ys.length ≤ 12 := done.sequence.size ▸ cap
  have atSlot (j : Nat) (hj : j < 53) : q.input j = w j := by
    have a : q.slot j = c.slot j := by
      simp only [q,c,Context.slot,Choose.context,context,hj,show j < 74 by omega,↓reduceIte,base]
    change load32 u.mem (q.slot j) = _
    rw [a,mem]
    exact done.mem.slots _ (show j < 98 by omega)
  have mapped : Stable q (ys.map Cell.key) := by
    suffices both : Stream.ArrayAt q.p q.entry.mem (regs q.entry 11) (ys.map Cell.key) ∧
        Separate q (regs q.entry 11) (ys.map Cell.key) from ⟨both.1,both.2⟩
    apply stream
    intro j k hk
    rw [List.getElem?_map] at hk
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hk
    have hj := (List.getElem?_eq_some_iff.mp hy).choose
    have off : regs u 11 + UInt32.ofNat (4*j) = c.slot (62+j) := by
      rw [keys,Context.slot,ite_eq_left (show 62+j < c.words from show 62+j < 74 by omega),
        show 4*(62+j) = 248+4*j by omega,UInt32.ofNat_add,UInt32.add_assoc]
      rfl
    refine ⟨?_,?_,away j (by omega)⟩
    · obtain ⟨a,b,d,_⟩ := layout.normal (62+j) (show 62+j < 98 by omega)
      change Stream.Readable p (regs u 11 + _)
      rw [off]
      exact ⟨a,b,d⟩
    · change load32 u.mem (regs u 11 + _) = _
      rw [mem,off,done.mem.slots _ (show 62+j < 98 by omega)]
      exact (done.rows j y hy).2.2.2
  have all (x : W) (hx : x.toNat ≤ (ys.map Cell.key).length) :
      (q.input (5+x.toNat) = raw os x ∧ q.input (18+x.toNat) = identifier os x) ∧
      q.input (36+x.toNat) = codeAt (ys.map Cell.margin) x := by
    rw [List.length_map] at hx
    rw [atSlot _ (by omega),atSlot _ (by omega),atSlot _ (by omega)]
    unfold raw identifier atRow codeAt
    cases e : x.toNat with
    | zero => exact ⟨⟨done.absent.1,done.absent.2.1⟩,done.absent.2.2⟩
    | succ j =>
      have hj : j < ys.length := by omega
      have hy := List.getElem?_eq_getElem hj
      have look := matches'.lookup j _ hy
      obtain ⟨r,id,m,_⟩ := done.rows j _ hy
      simp only [List.getElem?_cons_succ,List.getElem?_map,hy,Option.map_some,Option.getD_some,
        show 5+j.succ = 6+j by omega,show 18+j.succ = 19+j by omega,show 36+j.succ = 37+j by omega]
      exact ⟨⟨r.trans look.1.symm,id.trans look.2.symm⟩,m⟩
  have mine := (atSlot 1 (by decide)).trans done.mine
  refine ⟨⟨⟨mapped,?_,?_,?_⟩,⟨matches'.entries,fun x hx => (all x hx).1⟩,fun x hx => (all x hx).2⟩,
    mine,(atSlot 2 (by decide)).trans done.prior,(atSlot 3 (by decide)).trans done.since,
    (atSlot 4 (by decide)).trans done.now⟩
  · rw [atSlot 0 (by decide),done.count,List.length_map]
  · rw [List.length_map];exact bound
  · rw [mine,List.length_map]
    simpa using settled_bound (regs (context p σ code s).entry 13) 0 0 ys (by decide)

end GlideRV.Bridge.Fill
