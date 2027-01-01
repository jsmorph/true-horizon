import rv32.glide.Issued
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

-- The suffix after n completed rows in a fully sampled sweep. The flag
-- records whether the separate destination is written. Gaps may change
-- all bytes outside the completed prefix and the final destination.
inductive History (p : Platform) (σ : Nat → W) (code : Code) (base : W) (post : Bytes) :
    Bytes → Nat → Bool → Prop where
  | done {n} : History p σ code base post post n false
  | gap {m m' n d} : Work.Prefix base n m m' → History p σ code base post m' n d →
      History p σ code base post m n d
  | row {s t : State} {j v d} : regs s 8 = base → Guarded (p:=p) (σ:=σ) (code:=code) j v s t true base (Work.count s).toNat →
      History p σ code base post t.mem ((Work.count s).toNat+1) d →
      History p σ code base post j.plane.mem (Work.count s).toNat d
  | destination {s t : State} {j v n} :
      regs s 8 = base → Guarded (p:=p) (σ:=σ) (code:=code) j v s t false base n →
      Work.Prefix base n t.mem post →
      (∀ i, i < 10 → load32 post (Work.dst s false i) = load32 t.mem (Work.dst s false i)) →
      History p σ code base post j.plane.mem n true

variable {p : Platform} {σ : Nat → W} {code : Code} {base : W} {post m : Bytes} {n : Nat} {d : Bool}

-- Forget the numerical execution, retaining each linked copy and gap.
theorem History.copies (h : History p σ code base post m n d) :
    ∃ k, Work.Later p σ code base m n post k := by
  induction h with
  | done => exact ⟨_,.done⟩
  | gap frame _ ih =>
    obtain ⟨k,tail⟩ := ih
    exact ⟨k,.gap frame tail⟩
  | row ptr row _ ih =>
    obtain ⟨k,tail⟩ := ih
    exact ⟨k,.gap row.preserve (.copy ptr row.issued.result.1 row.issued.result.2.1 tail)⟩
  | destination ptr row keep _ =>
    exact ⟨_,.gap row.preserve (.copy ptr row.issued.result.1 row.issued.result.2.1 (.gap keep .done))⟩

-- The source witness contains the actual transfer into the recorded
-- slot and the sweep from that transfer to the publication memory.
def Source (j : Trip p σ code) (v : Values) (post : Bytes) (k : Nat) :=
  ∃ s t f, Issued j v s t f ∧ Sweep p σ code s t f post ∧ Work.offset s f = k

def Sampled (p : Platform) (σ : Nat → W) (code : Code) (post : Bytes) (k : Nat) :=
  ∃ (j : Trip p σ code) (v : Values), Source j v post k

theorem Source.origin {j : Trip p σ code} {v : Values} {k : Nat}
    (src : Source j v post k) : Origin j v (Work.capture post) k := by
  obtain ⟨s,t,f,h,tail,rfl⟩ := src
  exact h.result.2.2 post tail

theorem History.sources (h : History p σ code base post m n d)
    (owner : slot (load32 post array) (load32 post back) = base)
    (count : (load32 m (base+412)).toNat = n) (cap : n ≤ 12) :
    (∀ i, n ≤ i → i < length (Work.capture post) → Sampled p σ code post (416+40*i)) ∧
    (d = true → Sampled p σ code post 920) := by
  induction h with
  | @done n =>
    have size : length (Work.capture post) = n := by
      rw [length,sizeWord,Work.captured,owner,count,ite_eq_left cap]
    exact ⟨fun i a b => False.elim (by omega),by simp⟩
  | @gap m m' n d frame _ ih =>
    have same : load32 m' (base+412) = load32 m (base+412) := frame.word 412 (by decide) (by omega)
    exact ih (by rw [same];exact count) cap
  | @row s t j v d ptr row rest ih =>
    obtain ⟨layout,copy,_⟩ := row.issued.result
    have bound := layout.available rfl
    have incr : (load32 t.mem (base+412)).toNat = (Work.count s).toNat+1 := by
      rw [←ptr,←show Work.countAt s = regs s 8+412 from rfl,(copy.result layout).1]
      change (Work.count s+1).toNat = _
      rw [UInt32.toNat_add,show (1:W).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨later,last⟩ := ih incr (by omega)
    refine ⟨?_,last⟩
    intro i lo hi
    rcases Nat.eq_or_lt_of_le lo with rfl|lt
    · refine ⟨j,v,s,t,true,row.issued,⟨owner.trans ptr.symm,?_⟩,rfl⟩
      rw [ptr]
      exact rest.copies
    · exact later i lt hi
  | @destination s t j v n ptr row keep same =>
    have steps : Work.Later p σ code base j.plane.mem n post n :=
      .gap row.preserve (.copy ptr row.issued.result.1 row.issued.result.2.1 (.gap keep .done))
    have eq := (steps.retain cap count).2.2.1
    have size : length (Work.capture post) = n := by
      rw [length,sizeWord,Work.captured,owner,eq,ite_eq_left cap]
    exact ⟨fun i a b => False.elim (by omega),
      fun _ => ⟨j,v,s,t,false,row.issued,⟨owner.trans ptr.symm,same⟩,rfl⟩⟩
end GlideRV.Bridge.Glue.Flow
