import rv32.glide.Sampled
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

-- No newer post between this publication and its take. An arbitrary
-- finite list of modeled posts can follow the take before the UI runs.
-- The unmodeled part of the host may write outside the acquired slot.
theorem sampled_update {p : Platform} {code : Code} {base : W} {b : Channel.Box Bytes}
    {worker dest : Bool} {s : State} (σ : Nat → W) (reader : Consumer p code)
    (region : Region base) (ok : Channel.Safe b) (w : Producer p code s worker)
    (control : Control s.mem b base) (index : regs s 11 = load32 s.mem back)
    (history : Scanned p σ code s.mem dest) (r : State) (pc : r.pc = Reader.site.pc-8)
    (global : regs r 3 = gp) :
    ∃ t v, Path p σ code s t ∧ t.pc = (postSite worker).pc + (if worker then 16 else 8) ∧
      Path p σ code {r with mem := t.mem} v ∧ v.pc = Reader.site.pc+42 ∧
      Held v.mem (Channel.taken (Channel.sent b (Work.capture s.mem))) (Work.capture s.mem) ∧
      (sizeWord (Work.capture s.mem)).toNat ≤ 12 ∧
      ∀ js : List Job, (∀ j ∈ js, Producer p code j.atCall j.worker) →
        ∃ n, Writes p σ code v.mem js n ∧
          ∀ (d : State) (e : Environment),
            (∀ i : W, i.toNat < 960 → d.mem (load32 v.mem current+i) = n (load32 v.mem current+i)) →
            UI p σ code e d (load32 v.mem current) → Present s.mem d dest →
            Decision p σ code e v.mem s.mem d := by
  obtain ⟨t,v,pub,stop,take,done,held,later⟩ :=
    Work.at_post σ reader region ok w control index r pc global
  refine ⟨t,v,pub,stop,take,done,held,history.rows.1,?_⟩
  intro js inputs
  obtain ⟨n,writes,stable⟩ := later js inputs
  refine ⟨n,writes,?_⟩
  intro d e unchanged ui present
  exact decision_image history held (fun i hi => (unchanged i hi).trans (stable d i hi)) ui present
end GlideRV.Bridge.Glue.Flow
