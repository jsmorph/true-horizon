import rv32.glide.Linked
open P4
namespace GlideRV
set_option maxHeartbeats 2000000

-- A completed call using the linked image. The host supplies the arguments
-- and threads the outputs. Each call can have different scratch registers.
abbrev Pair := W × W
def Invoked (pc : W) (bytes : List UInt8) (ops : body) (inputs : Regs → Prop) (output : Pair) :=
  ∃ (p : Platform) (σ : Nat → W) (code : Code) (s t : State),
    Includes (fetch pc bytes) code ∧ s.pc = pc ∧ Address s ∧ inputs (regs s) ∧
    run p σ code (ops.length+1) s = some t ∧ output = (regs t 10, regs t 11)

theorem invocation {pc bytes ops inputs output rule}
    (proof : Verified pc bytes ops rule) (call : Invoked pc bytes ops inputs output) :
    ∃ x, inputs x ∧ rule x output := by
  obtain ⟨p,σ,code,s,t,inc,entry,addr,args,ran,rfl⟩ := call
  obtain ⟨u,run',_,_,post⟩ := proof.2 p σ code s inc entry addr
  rw [ran] at run'
  cases Option.some.inj run'
  exact ⟨_,args,post⟩

def AdvanceCall (sample : Pair) (prev : W) (out : Pair) :=
  Invoked pc_advance app_advance advance
    (fun x => x 10 = sample.1 ∧ x 11 = sample.2 ∧ x 12 = prev) out

inductive Ray : List Pair → W → W → Prop where
  | done (p) : Ray [] p p
  | more {s xs p z out} : AdvanceCall s p z → z.2 = 1 → Ray xs z.1 out → Ray (s::xs) p out
  | stop {s xs p z} : AdvanceCall s p z → z.2 ≠ 1 → Ray (s::xs) p z.1

private theorem advance_call {s p z} (h : AdvanceCall s p z) : z = stepWords s.1 s.2 p := by
  obtain ⟨x,⟨a,b,c⟩,post⟩ := invocation advance_file.2.2 h
  simp only [AdvanceRule,a,b,c] at post
  obtain ⟨m,f⟩ := step_spec s.1 s.2 p
  exact Prod.ext (UInt32.toNat_inj.mp (post.1.trans m.symm)) (post.2.trans f.symm)

theorem ray_image {xs p out} (h : Ray xs p out) :
    out.toNat = max p.toNat (safeReach xs) := by
  suffices out = walk xs p by rw [this,walk_spec]
  induction h with
  | done => rfl
  | @more s xs p z out call ok _ ih =>
    cases s
    rw [walk,← advance_call call,ite_eq_left ok,← ih]
  | @stop s xs p z call failed =>
    cases s
    rw [walk,← advance_call call,ite_eq_right failed]

def LimitCall (best sample : Pair) (out : Pair) :=
  Invoked pc_limit app_limit limit
    (fun x => x 10 = best.1 ∧ x 11 = best.2 ∧ x 12 = sample.1 ∧ x 13 = sample.2) out

inductive Scan : List Pair → Pair → Pair → Prop where
  | done (p) : Scan [] p p
  | more {s xs p z out} : LimitCall p s z → Scan xs z out → Scan (s::xs) p out

-- The location returned is the first witness, including ties with arrival.
theorem minimum_image {xs p out} (h : Scan xs p out) :
    (∀ q ∈ p::xs, out.1.toNat ≤ q.1.toNat) ∧
    (p::xs).find? (fun q => q.1 == out.1) = some out := by
  induction h with
  | done => simp
  | @more s xs p z out call _ ih =>
    obtain ⟨x,⟨a,b,c,d⟩,post⟩ := invocation limit_file.2.2 call
    simp only [LimitRule,a,b,c,d] at post
    change z = (if s.1.toNat < p.1.toNat then s else p) at post
    obtain ⟨lo,first⟩ := ih
    have winner := lo z (by simp)
    have rest : ∀ q ∈ xs, out.1.toNat ≤ q.1.toNat := fun q mem => lo q (List.mem_cons_of_mem _ mem)
    split at post <;> subst z
    · have ne : p.1 ≠ out.1 := by intro eq; have hh := congrArg UInt32.toNat eq; omega
      exact ⟨by simp only [List.forall_mem_cons]; exact ⟨by omega,winner,rest⟩,
        by simpa only [List.find?_cons,beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true,↓reduceIte]
          using first⟩
    · refine ⟨by simp only [List.forall_mem_cons]; exact ⟨winner,by omega,rest⟩, ?_⟩
      by_cases eq : p.1 = out.1
      · simpa [eq] using first
      have ne : s.1 ≠ out.1 := by
        intro bad
        have hh := congrArg UInt32.toNat bad
        exact eq (UInt32.toNat_inj.mp (by omega))
      simpa [eq,ne] using first

open Lean in
run_cmd do
  for thm in [``ray_image, ``minimum_image] do
    for ax in ← collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {thm}"
end GlideRV
