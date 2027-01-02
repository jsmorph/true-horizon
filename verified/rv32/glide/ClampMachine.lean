import rv32.glide.ClampFloat
open P4
namespace GlideRV.Bridge.Glue.Flow.Clamp
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

inductive Instruction where
  | plain (i : Guard.Op')
  | move (toFloat : Bool) (d a : Fin 32)
  | select (minimum : Bool) (d a b : Fin 32)
  deriving DecidableEq

def parse (w : W) : Option Instruction := do
  let n := w.toNat
  let d := P4.field 32 (n/128)
  let a := P4.field 32 (n/32768)
  let b := P4.field 32 (n/1048576)
  if n%128 = 83 then
    let op := n/33554432
    let kind := n/4096%8
    if kind = 0 && b = 0 && (op = 120 || op = 112) then return .move (op == 120) d a
    if op = 20 && kind < 2 then return .select (kind == 0) d a b
  return .plain (← Guard.decodeOp w)

def words := (Geo.splitWords seconds.pc seconds.app).getD []
def image : Code := fun pc => words.lookup pc
def Installed (code : Code) := ∀ pc w, image pc = some w → code pc = some w

def schedule : List (W × Instruction) := [
  (0x401042ae,.plain (.plain (.full (.lui 15 0x401e1)))),
  (0x401042b2,.plain (.flw 13 15 288)),(0x401042b6,.plain (.flw 15 20 28)),
  (0x401042ba,.move true 14 0),(0x401042be,.plain (.plain (.half (.li 12 0)))),
  (0x401042c0,.select true 15 15 13),(0x401042c4,.plain (.plain (.half (.li 11 1)))),
  (0x401042c6,.plain (.plain (.full (.addi 21 27 1144)))),
  (0x401042ca,.select false 15 15 14),(0x401042ce,.move false 10 15),
  (0x401042d2,.plain (.plain (.full (.jal 1 1 615 1 0))))]

theorem linked : seconds.ok 40 = true ∧ cap.ok 4 = true ∧ cap.word = some limit ∧
    words.map Prod.fst = schedule.map Prod.fst ∧
    schedule.all (fun op => decide ((image op.1).bind parse = some op.2)) = true := by
  decide +kernel

def put (f : Guard.FP) (d : Fin 32) (v : W) : Guard.FP :=
  {f with reg := fun i => if i = d then v else f.reg i}

def select (f : Guard.FP) (minimum : Bool) (d a b : Fin 32) : Guard.FP :=
  let x := f.reg a
  let y := f.reg b
  {put f d (pick minimum x y) with invalid := f.invalid || signaling x || signaling y}

def effect (p : Platform) (σ : Nat → W) (s : State) (f : Guard.FP) :
    Instruction → Option Guard.Machine
  | .plain i => Guard.effect p σ s f i
  | .move true d a => some ⟨{s with pc := s.pc+4},put f d (s.x a)⟩
  | .move false d a => some ⟨next s d (f.reg a),f⟩
  | .select m d a b => some ⟨{s with pc := s.pc+4},select f m d a b⟩

def tick (p : Platform) (σ : Nat → W) (code : Code) (q : Guard.Machine) :=
  ((code q.cpu.pc).bind parse).bind (effect p σ q.cpu q.fp)

def run (p : Platform) (σ : Nat → W) (code : Code) : Nat → Guard.Machine → Option Guard.Machine
  | 0,q => some q
  | n+1,q => (tick p σ code q).bind (run p σ code n)

def Steps (p : Platform) (σ : Nat → W) (code : Code) (q v : Guard.Machine) (n : Nat) :=
  run p σ code n q = some v

theorem Steps.join {a b c : Guard.Machine} {n k : Nat} (h : Steps p σ code a b n)
    (j : Steps p σ code b c k) : Steps p σ code a c (n+k) := by
  unfold Steps at *
  induction n generalizing a with
  | zero => rw [Nat.zero_add];cases Option.some.inj h;exact j
  | succ n ih =>
    rw [run] at h
    rw [Nat.succ_add,run]
    cases e : tick p σ code a with
    | none => rw [e] at h;contradiction
    | some v => rw [e] at h;exact ih h

theorem step {pc : W} {i : Instruction} {f g : Guard.FP}
    (inst : Installed code) (loc : s.pc = pc)
    (op : (pc,i) ∈ schedule) (out : effect p σ s f i = some ⟨t,g⟩) :
    Steps p σ code ⟨s,f⟩ ⟨t,g⟩ 1 := by
  have yes := List.all_eq_true.mp linked.2.2.2.2 _ op
  have dec : (image pc).bind parse = some i := of_decide_eq_true yes
  have good : (code s.pc).bind parse = some i := by
    rw [loc]
    cases h : image pc with
    | none => rw [h] at dec;contradiction
    | some w => rw [inst pc w h];rw [h] at dec;exact dec
  simp only [Steps,run,tick,good,Option.bind_some,out]

end GlideRV.Bridge.Glue.Flow.Clamp
