import rv32.glide.ListedSelect
open P4
namespace GlideRV.Bridge.Glue.Flow.Listed
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def run (p : Platform) (σ : Nat → W) (code : Code) : Nat → State → Option State
  | 0,s => some s
  | n+1,s => (tick p σ code s).bind (run p σ code n)

theorem append {n m : Nat} (a : run p σ code n s = some t) (b : run p σ code m t = some u) :
    run p σ code (n+m) s = some u := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add];cases Option.some.inj a;exact b
  | succ n ih =>
    rw [run] at a
    rw [Nat.succ_add,run]
    cases e : tick p σ code s with
    | none => rw [e] at a;contradiction
    | some v => rw [e] at a;exact ih a

theorem Walk.executed (walk : Walk p σ code s t) : ∃ n, 0 < n ∧ run p σ code n s = some t := by
  induction walk with
  | once e => exact ⟨1,by decide,by rw [run,e];rfl⟩
  | join _ _ one two =>
    obtain ⟨n,pn,a⟩ := one
    obtain ⟨m,pm,b⟩ := two
    exact ⟨n+m,by omega,append a b⟩

-- Nonzero separated pointers, deliberately stale volatile registers,
-- thirteen claimed rows. The presence word matches the selected ID.
def malformed : State := {
  pc := searchBlock.pc, trace := [], reads := 0
  regs := fun i => if i.val = 17 then 0x1000 else if i.val = 26 then 0x3000 else 0xdeadbeef
  mem := fun a => if a = 0x119c then 13 else if a = 0x1380 ∨ a = 0x3380 then 42 else 0 }

def normal : Platform := ⟨fun a => (a-0x1000).toNat < 960 || (a-0x3000).toNat < 898, fun _ => false⟩

def observed (s : State) := (s.pc,regs s 20,regs s 15,regs s 11,regs s 12,regs s 13)

set_option maxRecDepth 38000 in
set_option maxHeartbeats 20000000 in
theorem overrun :
    (run normal (fun _ => 0) image 76 malformed).map observed =
      some (0x401040ea,0x1380,12,13,42,42) := by
  decide +kernel

end GlideRV.Bridge.Glue.Flow.Listed
