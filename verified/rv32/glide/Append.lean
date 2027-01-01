import rv32.glide.ThroughCopy
open P4
namespace GlideRV.Bridge.Glue.Work
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

-- A tail of the sweep after a listed copy. An unmodelled interval may
-- change any memory except the count and completed rows. Subsequent
-- linked copies instead need only the ordinary copy-entry layout.
def Prefix (base : W) (n : Nat) (m m' : Bytes) :=
  ∀ i : Nat, 412 ≤ i → i < 416 + 40*n → m' (base+UInt32.ofNat i) = m (base+UInt32.ofNat i)

inductive Later (p : Platform) (σ : Nat → W) (code : Code) (base : W) :
    Bytes → Nat → Bytes → Nat → Prop where
  | done {m n} : Later p σ code base m n m n
  | gap {m n u z k} : Prefix base n m u → Later p σ code base u n z k →
      Later p σ code base m n z k
  | copy {s t : State} {f n z k} :
      regs s 8 = base → Ranges p s f → Stored p σ code s t f (Flow.copyEnd f) →
      Later p σ code base t.mem (if f then n+1 else n) z k →
      Later p σ code base s.mem n z k

variable {p : Platform} {σ : Nat → W} {code : Code} {base : W} {s t : State}
    {f : Bool} {m z : Bytes} {n k : Nat}

theorem Prefix.word {m' : Bytes} (h : Prefix base n m m') (i : Nat)
    (lo : 412 ≤ i) (hi : i+4 ≤ 416+40*n) :
    load32 m' (base+UInt32.ofNat i) = load32 m (base+UInt32.ofNat i) := by
  have a := h i lo (by omega)
  have b := h (i+1) (by omega) (by omega)
  have c := h (i+2) (by omega) (by omega)
  have d := h (i+3) (by omega) (by omega)
  simp only [UInt32.ofNat_add,←UInt32.add_assoc,show UInt32.ofNat 1 = 1 by rfl,show UInt32.ofNat 2 = 2 by rfl,show UInt32.ofNat 3 = 3 by rfl] at b c d
  rw [load32,load32,a,b,c,d]

theorem copy_prior (layout : Ranges p s f) (exec : Stored p σ code s t f (Flow.copyEnd f))
    (size : (count s).toNat = n) (bound : n ≤ 12) (i : Nat)
    (lo : 416 ≤ i) (hi : i < 416+40*n) :
    t.mem (regs s 8 + UInt32.ofNat i) = s.mem (regs s 8 + UInt32.ofNat i) := by
  have room := layout.room
  have above : 416+40*n ≤ offset s f := by
    cases f <;> simp [offset,size] <;> omega
  have pos : (regs s 8 + UInt32.ofNat i).toNat = (regs s 8).toNat + i := by
    rw [UInt32.toNat_add,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (show i < 2^32 by omega),
        Nat.mod_eq_of_lt (by omega)]
  apply (exec.result layout).2.2
  · intro _
    rw [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,pos,count_pos layout]
    simp only [UInt32.reduceToNat]
    omega
  · intro j hj
    have limits := bounds layout
    rw [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,pos,position layout j hj]
    simp only [UInt32.reduceToNat]
    omega

theorem Later.retain (tail : Later p σ code base m n z k) (initial : n ≤ 12)
    (counted : (load32 m (base+412)).toNat = n) :
    n ≤ k ∧ k ≤ 12 ∧ (load32 z (base+412)).toNat = k ∧
    ∀ i : Nat, 416 ≤ i → i < 416+40*n → z (base+UInt32.ofNat i) = m (base+UInt32.ofNat i) := by
  induction tail with
  | done => exact ⟨Nat.le_refl _,initial,counted,fun _ _ _ => rfl⟩
  | @gap m n u z k frame _ ih =>
    have same : load32 u (base+412) = load32 m (base+412) := frame.word 412 (by decide) (by omega)
    obtain ⟨small,bound,last,kept⟩ := ih initial (by rw [same];exact counted)
    exact ⟨small,bound,last,fun i a b => (kept i a b).trans (frame i (by omega) b)⟩
  | @copy s t f n z k addr layout exec _ ih =>
    subst base
    have size : (count s).toNat = n := counted
    have lim := layout.available
    have next : (if f then n+1 else n) ≤ 12 := by
      cases f
      · exact initial
      · have := lim rfl;change n+1 ≤ 12;omega
    have actual : (load32 t.mem (regs s 8+412)).toNat = (if f then n+1 else n) := by
      rw [←show countAt s = regs s 8+412 from rfl,(exec.result layout).1]
      split
      · rw [UInt32.toNat_add,size,show (1:W).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
      · exact size
    obtain ⟨small,bound,last,kept⟩ := ih next actual
    have monotone : n ≤ (if f then n+1 else n) := by split <;> omega
    refine ⟨Nat.le_trans monotone small,bound,last,?_⟩
    intro i a b
    exact (kept i a (by omega)).trans (copy_prior layout exec size initial i a b)

-- All later copy steps are discharged by their executed write sets.
-- Membership follows from the final count, not a separate membership input.
theorem posted (layout : Ranges p s true) (exec : Stored p σ code s t true (Flow.copyEnd true))
    (tail : Later p σ code (regs s 8) t.mem ((count s).toNat+1) z k)
    (owner : slot (load32 z array) (load32 z back) = regs s 8) :
    Remains s t true z ∧ length (capture z) = k ∧ (count s).toNat < k ∧
    field (capture z) (count s).toNat ∈ fields (capture z) := by
  have bound := layout.available rfl
  have atCount : (load32 t.mem (regs s 8+412)).toNat = (count s).toNat+1 := by
    rw [←show countAt s = regs s 8+412 from rfl,(exec.result layout).1]
    change (count s+1).toNat = _
    rw [UInt32.toNat_add,show (1:W).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨small,cap,actual,kept⟩ := tail.retain (by omega) atCount
  have len : length (capture z) = k := by
    rw [length,sizeWord,captured,owner,actual,ite_eq_left cap]
  refine ⟨⟨owner,?_⟩,len,small,List.mem_map.mpr ⟨_,List.mem_range.mpr (len.symm ▸ small),rfl⟩⟩
  intro i hi
  let j := 416+40*(count s).toNat+4*i
  have loc : dst s true i = regs s 8 + UInt32.ofNat j := by
    have room := layout.room
    apply UInt32.toNat_inj.mp
    rw [position layout i hi,UInt32.toNat_add,UInt32.toNat_ofNat']
    simp only [offset,ite_true,j]
    omega
  rw [loc,load32,load32]
  have byte (l : Nat) (hl : l < 4) := kept (j+l) (by unfold j;omega) (by unfold j;omega)
  have a := byte 1 (by decide)
  have b := byte 2 (by decide)
  have c := byte 3 (by decide)
  simp only [UInt32.ofNat_add,←UInt32.add_assoc,show UInt32.ofNat 1 = 1 by rfl,show UInt32.ofNat 2 = 2 by rfl,show UInt32.ofNat 3 = 3 by rfl] at a b c
  rw [kept j (by unfold j;omega) (by unfold j;omega),a,b,c]
end GlideRV.Bridge.Glue.Work
