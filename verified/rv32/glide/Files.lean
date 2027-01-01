import rv32.Image
import rv32.glide.Wind
import rv32.glide.Costs
import rv32.glide.Point
open P4
namespace GlideRV

elab "glideApp% " addr:num size:num : term => do
  return Lean.toExpr (← Dwell.extractAt false addr.getNat size.getNat)
elab "glideElf% " addr:num size:num : term => do
  return Lean.toExpr (← Dwell.extractAt true addr.getNat size.getNat)

def fetch (base : W) (bytes : List UInt8) : Code := fun pc =>
  if base ≤ pc ∧ pc % 4 = 0 then (Dwell.unpack bytes)[(pc.toNat-base.toNat)/4]? else none

-- No restriction on instructions outside the claimed address interval.
def Includes (part whole : Code) := ∀ pc w, part pc = some w → whole pc = some w

private theorem move {c d : Code} (incl : Includes c d) (pc : W) (i : Instr)
    (h : (c pc).bind decode = some i) : (d pc).bind decode = some i := by
  cases e : c pc with
  | none => rw [e] at h; contradiction
  | some w => rw [incl pc w e, ← e]; exact h

private theorem extend {c d : Code} (incl : Includes c d) (pc : W) (ops : body)
    (h : installed c pc ops = true) : installed d pc ops = true := by
  induction ops generalizing pc with
  | nil =>
    simp only [installed,decide_eq_true_eq] at *
    exact move incl _ _ h
  | cons i ops ih =>
    simp only [installed,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1,move incl _ _ h.1.2⟩,ih _ h.2⟩

def Exact (addr : W) (app : List UInt8) (ops : body) : Prop :=
  addr % 4 = 0 ∧ app.length = 4*(ops.length+1) ∧
  Dwell.unpack app = (ops.map Op.instr ++ [ret]).map (fun i => UInt32.ofNat (encodeNat i))
instance (addr : W) (app : List UInt8) (ops : body) : Decidable (Exact addr app ops) := by
  unfold Exact; infer_instance

def Verified (addr : W) (app : List UInt8) (ops : body) (rule : Regs → W × W → Prop) :=
  Exact addr app ops ∧
  ∀ (p : Platform) (σ : Nat → W) (code : Code) (s : State),
    Includes (fetch addr app) code → s.pc = addr → Address s →
    ∃ t, run p σ code (ops.length+1) s = some t ∧ t.pc = s.x 1 ∧ Same s t ∧
         rule (regs s) (regs t 10, regs t 11)

theorem verify {addr : W} {app : List UInt8} {ops : body} {rule : Regs → W × W → Prop}
    (size : Exact addr app ops)
    (decoded : installed (fetch addr app) addr ops = true)
    (spec : ∀ r, r 0 = 0 → rule r (result ops r)) :
    Verified addr app ops rule := by
  refine ⟨size, ?_⟩
  intro p σ code s incl pc aligned
  have h := extend incl _ _ decoded
  rw [← pc] at h
  obtain ⟨t,done,target,frame,values⟩ := runs p σ code ops s h aligned
  refine ⟨t,done,target,frame,?_⟩
  rw [values]
  exact spec _ rfl
end GlideRV
