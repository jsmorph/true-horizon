import rv32.glide.Actual
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

-- Publication, actual coordinate comparison, listed search, screen guard,
-- field loads and history reload on the same acquired version.
theorem screen_update {lib : Geo.ROM} {base : W} {worker dest : Bool} {b : Channel.Box Bytes}
    (σ : Nat → W) (arith : Geo.Arithmetic lib) (reader : Consumer p code) (region : Region base)
    (ok : Channel.Safe b) (w : Producer p code s worker) (control : Control s.mem b base)
    (index : regs s 11 = load32 s.mem back) (history : Scanned p σ code s.mem dest)
    (flag : Work.capture s.mem 896 ≠ 0 → dest = true)
    (r : State) (pc : r.pc = Reader.site.pc-8) (global : regs r 3 = gp) :
    ∃ t v, Path p σ code s t ∧ t.pc = (postSite worker).pc + (if worker then 16 else 8) ∧
      Path p σ code {r with mem := t.mem} v ∧ v.pc = Reader.site.pc+42 ∧
      Held v.mem (Channel.taken (Channel.sent b (Work.capture s.mem))) (Work.capture s.mem) ∧
      (sizeWord (Work.capture s.mem)).toNat ≤ 12 ∧
      ∀ js : List Job, (∀ j ∈ js, Producer p code j.atCall j.worker) →
        ∃ n, Writes p σ code v.mem js n ∧
          ∀ (a : State) (f : Guard.FP) (e : Environment) (c : Span.Calls) (g : Guard.FP),
            (∀ i : W, i.toNat < 960 → a.mem (load32 v.mem current+i) = n (load32 v.mem current+i)) →
            ScreenInputs p σ code lib f e c g a (load32 v.mem current) (Work.capture s.mem) →
            ∃ x, Guard.Execution p σ code lib f a x (Work.capture s.mem) ∧ Actual p σ code e c g v.mem s.mem a x := by
  obtain ⟨t,v,pub,stop,take,done,held,later⟩ :=
    Work.at_post σ reader region ok w control index r pc global
  refine ⟨t,v,pub,stop,take,done,held,history.rows.1,?_⟩
  intro js inputs
  obtain ⟨n,writes,stable⟩ := later js inputs
  refine ⟨n,writes,?_⟩
  intro a f env c g unchanged cfg
  exact screen_image arith history flag held (fun i hi => (unchanged i hi).trans (stable a i hi)) cfg

end GlideRV.Bridge.Glue.Flow
