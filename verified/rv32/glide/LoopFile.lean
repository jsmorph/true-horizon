import rv32.glide.ScanProof
open P4
namespace GlideRV.Stream

def Integrity (base : W) (bytes : List UInt8) (l : Loop) :=
  base%4 = 0 ∧ bytes.length = 4*(instructions l).length ∧
  Dwell.unpack bytes = (instructions l).map (fun i => UInt32.ofNat (encodeNat i))
instance (base : W) (bytes : List UInt8) (l : Loop) : Decidable (Integrity base bytes l) := by
  unfold Integrity;infer_instance

def Contract := Regs → List W → W × W → Prop
def Checked (base : W) (bytes : List UInt8) (l : Loop) (spec : Contract) :=
  Integrity base bytes l ∧
  ∀ (p : Platform) (σ : Nat → W) (code : Code) (s : State) (xs : List W),
    Includes (fetch base bytes) code → s.pc = base → Address s →
    (regs s 16).toNat = xs.length → ArrayAt p s.mem (regs s 17) xs →
    ∃ t, run p σ code (steps l xs.length) s = some t ∧ t.pc = s.x 1 ∧ Same s t ∧
      spec (regs s) xs (regs t 10,regs t 11)

theorem checkLoop {base bytes l spec}
    (i : Integrity base bytes l) (lay : Layout (fetch base bytes) base l)
    (law : ∀ r xs, r 0 = 0 → spec r xs (compute l r xs 10,compute l r xs 11)) :
    Checked base bytes l spec := by
  refine ⟨i,?_⟩
  intro p σ code s xs ext pc addr count mem
  obtain ⟨t,a,b,c,d⟩ := terminates p σ ext xs s (by rw [pc];exact lay : Layout _ _ l) addr count mem
  refine ⟨t,a,b,c,?_⟩
  rw [d]
  exact law _ _ rfl
end GlideRV.Stream
