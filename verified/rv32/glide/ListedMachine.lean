import rv32.glide.GeoUpdate
open P4
namespace GlideRV.Bridge.Glue.Flow.Listed
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

-- The search runs with full pointers and the ambient register file.
inductive Instr' where
  | regular (i : Geo.I)
  | unsigned (d a : Fin 32) (off : W)
  | load (d a : Fin 32) (off : W)
  | relative (off : W)
  deriving DecidableEq

def parse (w : W) : Option Instr' := do
  let n := w.toNat
  if n%128 = 3 && n/4096%8 = 5 then
    return .unsigned (P4.field 32 (n/128)) (P4.field 32 (n/32768)) (sext 12 (n/1048576))
  if n%4 = 1 && n/8192 = 5 then return .relative (cj n)
  if n%4 = 0 && n/8192 = 2 then
    return .load (P4.field 32 (8+n/4%8)) (P4.field 32 (8+n/128%8))
      (UInt32.ofNat (n/32%2*64+n/1024%8*8+n/64%2*4))
  return .regular (← Geo.decodeI w)

def readHalf (p : Platform) (a : W) := a%2 = 0 ∧ p.device a = false ∧ p.mapped a 2 = true
instance (p : Platform) (a : W) : Decidable (readHalf p a) := by unfold readHalf;infer_instance

def effect (p : Platform) (σ : Nat → W) (s : State) : Instr' → Option State
  | .regular i => Geo.executeI p σ s i
  | .unsigned d a k =>
    if readHalf p (s.x a+k) then some (next s d (half s.mem (s.x a+k))) else none
  | .load d a k =>
    (loadWord p σ s (s.x a+k)).map fun (v,t) => Geo.halfReg t d v
  | .relative k => jump s (s.pc+k)

def tick (p : Platform) (σ : Nat → W) (code : Code) (s : State) :=
  ((code s.pc).bind parse).bind (effect p σ s)

def words := (Geo.splitWords searchBlock.pc searchBlock.app).getD []
def image : Code := fun pc => words.lookup pc
def Installed (code : Code) := ∀ pc w, image pc = some w → code pc = some w

def schedule : List (W × Instr') := [
  (0x4010432e,.unsigned 12 27 896),(0x40104332,.regular (.half (.lui 15 16))),
  (0x40104334,.regular (.half (.addi 15 63))),(0x40104336,.regular (.full (.beq 12 15 0 5 1 0))),
  (0x4010433a,.regular (.full (.lw 11 18 412))),(0x4010433e,.regular (.full (.bge 0 11 0 4 13 0))),
  (0x40104342,.regular (.full (.addi 14 18 416))),(0x40104346,.regular (.half (.li 15 0))),
  (0x40104348,.relative 12),(0x4010434a,.regular (.half (.addi 15 1))),
  (0x4010434c,.regular (.full (.addi 14 14 40))),(0x40104350,.regular (.full (.beq 15 11 0 4 4 0))),
  (0x40104354,.load 13 14 0),(0x40104356,.regular (.full (.bne 13 12 1 63 10 1))),
  (0x4010435a,.regular (.full (.addi 14 0 40))),(0x4010435e,.regular (.full (.mul 20 15 14))),
  (0x40104362,.regular (.full (.addi 20 20 416))),(0x40104366,.regular (.half (.add 20 18))),
  (0x40104368,.relative (0x401040ea-0x40104368))]

def correct (op : W × Instr') := decide ((image op.1).bind parse = some op.2)

theorem linked : searchBlock.ok 60 = true ∧ words.map Prod.fst = schedule.map Prod.fst ∧
    schedule.all correct = true := by
  decide +kernel

-- Nonempty paths concatenate without resetting hidden state.
inductive Walk (p : Platform) (σ : Nat → W) (code : Code) : State → State → Prop
  | once {a b} : tick p σ code a = some b → Walk p σ code a b
  | join {a b c} : Walk p σ code a b → Walk p σ code b c → Walk p σ code a c

theorem step {pc : W} {i : Instr'} (inst : Installed code) (loc : s.pc = pc)
    (op : (pc,i) ∈ schedule) (out : effect p σ s i = some t) :
    Walk p σ code s t := by
  have yes := List.all_eq_true.mp linked.2.2 _ op
  have dec : (image pc).bind parse = some i := of_decide_eq_true yes
  apply Walk.once
  rw [tick,loc]
  cases e : image pc with
  | none => rw [e] at dec;contradiction
  | some w => rw [inst pc w e];rw [e] at dec;rw [dec,Option.bind_some];exact out

structure Stable (s t : State) : Prop extends Geo.Fixed s t where
  mem : t.mem = s.mem

theorem Stable.join (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨a.toFixed.join b.toFixed,b.mem.trans a.mem⟩

structure Access (p : Platform) (s : State) : Prop where
  id : readHalf p (regs s 27+896)
  size : Stream.Readable p (regs s 18+412)
  rows : ∀ i : Nat, i < 12 → Stream.Readable p (regs s 18+UInt32.ofNat (416+40*i))

theorem Access.move (a : Access p s) (f : Geo.Fixed s t) : Access p t := by
  refine ⟨?_,?_,?_⟩
  · rw [f.pane];exact a.id
  · rw [f.data];exact a.size
  · rw [f.data];exact a.rows

theorem Stable.same (h : Stable s t) : view t = view s ∧ panelAt t = panelAt s := by
  constructor <;> funext i <;> simp only [view,panelAt,h.mem,h.data,h.pane]

end GlideRV.Bridge.Glue.Flow.Listed
