import rv32.glide.WorkerReturnMachine
import rv32.glide.SpanRegs
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerReturn
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000

def offsets : List W :=
  [200,196,192,188,184,180,176,172,168,164,160,156,140,136,132,128,124]

def Mapped (p : Platform) (m : M) :=
  ∀ k, k ∈ offsets → Span.normal p (m.cpu.x 2+k) 4 = true

-- Check stack admission and sequential instruction locations without
-- expanding the nested register updates.
def Shape (p : Platform) : W → W → List (W × Op) → Prop
  | _, _, [] => True
  | sp, pc, (a,op)::xs => pc = a ∧
    match op with
    | .move d _ => d ≠ 2 ∧ Shape p sp (pc+2) xs
    | .restore d k => d ≠ 2 ∧ Span.normal p (sp+k) 4 = true ∧ Shape p sp (pc+2) xs
    | .floatRestore _ k => Span.normal p (sp+k) 4 = true ∧ Shape p sp (pc+2) xs
    | .pop n => Shape p (sp+n) (pc+2) xs
    | .ret _ => xs = []

theorem ready_shape (p : Platform) (m : M) (xs : List (W × Op))
    (h : Shape p (m.cpu.x 2) m.cpu.pc xs) : Ready p m xs := by
  induction xs generalizing m with
  | nil => trivial
  | cons row xs ih =>
    obtain ⟨pc,op⟩ := row
    obtain ⟨loc,rest⟩ := h
    cases op with
    | move d a =>
      obtain ⟨ne,next⟩ := rest
      refine ⟨loc,rfl,ih (execute m (.move d a)) ?_⟩
      change Shape p ((m.cpu.setX d (m.cpu.x a)).x 2) (m.cpu.pc+2) xs
      rw [Span.write _ _ _ _ (Ne.symm ne)]
      exact next
    | restore d k =>
      obtain ⟨ne,map,next⟩ := rest
      refine ⟨loc,map,ih (execute m (.restore d k)) ?_⟩
      change Shape p ((m.cpu.setX d (load32 m.cpu.mem (m.cpu.x 2+k))).x 2) (m.cpu.pc+2) xs
      rw [Span.write _ _ _ _ (Ne.symm ne)]
      exact next
    | floatRestore d k =>
      exact ⟨loc,rest.1,ih (execute m (.floatRestore d k)) rest.2⟩
    | pop n =>
      exact ⟨loc,rfl,ih (execute m (.pop n)) rest⟩
    | ret a =>
      change xs = [] at rest
      subst xs
      exact ⟨loc,rfl,True.intro⟩

theorem ready (p : Platform) (m : M) (pc : m.cpu.pc = entry) (ok : Mapped p m) :
    Ready p m schedule := by
  apply ready_shape
  rw [pc]
  simp only [schedule,Shape]
  repeat' apply And.intro
  all_goals first | exact True.intro | (apply ok; decide +kernel) | decide +kernel


end GlideRV.Bridge.Glue.Flow.WorkerReturn
