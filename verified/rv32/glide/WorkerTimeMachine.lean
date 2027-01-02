import rv32.glide.FP32Ops
import rv32.glide.SpanCPU
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerTime
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

abbrev M := Guard.Machine
abbrev R := Fin 32
def entry : W := 0x40104fe0
def merge : W := 0x40105010
def exit : W := 0x40105014
def body : Slice := ⟨entry,glideApp% 0x40104fe0 52,glideElf% 0x40104fe0 52⟩
def noSpeed : Slice := ⟨0x4010504e,glideApp% 0x4010504e 10,glideElf% 0x4010504e 10⟩
def ten : Slice := ⟨0x401e0ae4,glideApp% 0x401e0ae4 4,dataWord% 0x401e0ae4⟩
def one : Slice := ⟨0x401e08c8,glideApp% 0x401e08c8 4,dataWord% 0x401e08c8⟩
def hour : Slice := ⟨0x401e0cd4,glideApp% 0x401e0cd4 4,dataWord% 0x401e0cd4⟩
def infinity : Slice := ⟨0x401e0928,glideApp% 0x401e0928 4,dataWord% 0x401e0928⟩

inductive Op where
  | ordinary (i : Span.Action)
  | cvt (d a : R)
  | divide (d a b : R)
  | multiply (d a b : R)
  | less (d a b : R)
  | fsw (v a : R) (k : W)
  deriving DecidableEq

def decode (pc w : W) : Option Op := do
  let n := w.toNat
  if n%4 == 3 && n%128 == 83 then
    let d := P4.field 32 (n/128)
    let a := P4.field 32 (n/32768)
    let b := P4.field 32 (n/1048576)
    let rm := n/4096%8
    let f := n/33554432
    if rm == 7 && f == 104 && b == 1 then return .cvt d a
    if rm == 7 && f == 12 then return .divide d a b
    if rm == 7 && f == 8 then return .multiply d a b
    if rm == 1 && f == 80 then return .less d a b
    return .ordinary (← Span.parse pc w)
  if n < 65536 && n%4 == 1 && n/8192 == 6 then
    let k := sext 9 (n/4096%2*256+n/32%4*64+n/4%2*32+n/1024%4*8+n/8%4*2)
    return .ordinary (.branch .eq (P4.field 32 (n/128%8+8)) 0 (pc+k))
  if n < 65536 && n%4 == 0 && n/8192 == 7 then
    return .fsw (P4.field 32 (n/4%8+8)) (P4.field 32 (n/128%8+8))
      (UInt32.ofNat (n/32%2*64+n/1024%8*8+n/64%2*4))
  return .ordinary (← Span.parse pc w)

def words := ((Geo.splitWords body.pc body.app).getD []) ++
    ((Geo.splitWords noSpeed.pc noSpeed.app).getD [])
def image : Code := fun pc => words.lookup pc

def Installed (code : Code) := ∀ pc w, image pc = some w → code pc = some w
def schedule : List (W × Op) := [
  (entry,.ordinary (.assign 15 (.read 2 72 4))),
  (0x40104fe2,.ordinary (.assign 14 (.inc 0 0x401e1000))),
  (0x40104fe6,.ordinary (.flw 13 14 0xfffffae4)),
  (0x40104fea,.cvt 15 15),
  (0x40104fee,.ordinary (.assign 15 (.inc 0 0x401e1000))),
  (0x40104ff2,.ordinary (.flw 14 15 0xfffff8c8)),
  (0x40104ff6,.divide 15 15 13),
  (0x40104ffa,.less 15 14 15),
  (0x40104ffe,.ordinary (.branch .eq 15 0 0x4010504e)),
  (0x40105000,.divide 15 8 15),
  (0x40105004,.ordinary (.assign 15 (.inc 0 0x401e1000))),
  (0x40105008,.ordinary (.flw 14 15 0xfffffcd4)),
  (0x4010500c,.multiply 15 15 14),
  (merge,.ordinary (.assign 1 (.read 2 204 4))),
  (0x40105012,.fsw 15 8 28),
  (0x4010504e,.ordinary (.assign 15 (.inc 0 0x401e1000))),
  (0x40105052,.ordinary (.flw 15 15 0xfffff928)),
  (0x40105056,.ordinary (.jump merge))]

theorem linked : body.ok 52 = true ∧ noSpeed.ok 10 = true ∧ ten.ok 4 = true ∧
    one.ok 4 = true ∧ hour.ok 4 = true ∧ infinity.ok 4 = true ∧
    ten.word = some 0x41200000 ∧ one.word = some 0x3f800000 ∧ hour.word = some 0x45610000 ∧
    infinity.word = some 0x7f800000 ∧ words.map Prod.fst = schedule.map Prod.fst ∧
    schedule.all (fun row => decide ((image row.1).bind (decode row.1) = some row.2)) = true := by
  decide +kernel

def linkedWords : List (W × W) :=
  [(entry,0x47a6),(0x40104fe2,0x401e1737),(0x40104fe6,0xae472687),(0x40104fea,0xd017f7d3),
   (0x40104fee,0x401e17b7),(0x40104ff2,0x8c87a707),(0x40104ff6,0x18d7f7d3),(0x40104ffa,0xa0f717d3),
   (0x40104ffe,0xcba1),(0x40105000,0x18f477d3),(0x40105004,0x401e17b7),(0x40105008,0xcd47a707),
   (0x4010500c,0x10e7f7d3),(merge,0x40be),(0x40105012,0xec5c),(0x4010504e,0x401e17b7),
   (0x40105052,0x9287a787),(0x40105056,0xbf6d)]
theorem exactWords : words = linkedWords := by decide +kernel
theorem lookupWord (pc : W) : image pc = linkedWords.lookup pc := by
  unfold image
  rw [exactWords]
theorem lookupOp {pc w : W} {op : Op} (inSchedule : (pc,op) ∈ schedule)
    (word : linkedWords.lookup pc = some w) : decode pc w = some op := by
  have h := List.all_eq_true.mp linked.2.2.2.2.2.2.2.2.2.2.2 _ inSchedule
  have yes := of_decide_eq_true h
  rw [lookupWord,word] at yes
  exact yes

def quietCalls : Span.Calls := ⟨fun m r => regs m.cpu r,fun m => m.fp⟩
def quietEnv : Environment := ⟨fun _ _ => false,fun _ _ => 0,fun _ => false,fun _ _ m => m⟩
def invalidDiv (a b : W) := Clamp.signaling a || Clamp.signaling b ||
  (FP32.inf a && FP32.inf b) || (FP32.zero a && FP32.zero b)
def invalidMul (a b : W) := Clamp.signaling a || Clamp.signaling b ||
  (FP32.inf a && FP32.zero b) || (FP32.zero a && FP32.inf b)

-- Dynamic rounding-mode instructions execute with round-to-nearest-even.
-- The model records the sticky invalid flag; the other FCSR flags are
-- outside the current claim.
def arithmetic (m : M) (d : R) (v : W) (bad : Bool) : M :=
  ⟨{m.cpu with pc := m.cpu.pc+4},{Clamp.put m.fp d v with invalid := m.fp.invalid || bad}⟩

def effect (p : Platform) (m : M) (w : W) : Op → Option M
  | .ordinary i => if Span.access p m.cpu i then some (Span.execute quietEnv quietCalls m w i) else none
  | .cvt d a => some (arithmetic m d (FP32.fromNat (m.cpu.x a).toNat) false)
  | .divide d a b => some (arithmetic m d (FP32.quotient (m.fp.reg a) (m.fp.reg b)) (invalidDiv (m.fp.reg a) (m.fp.reg b)))
  | .multiply d a b => some (arithmetic m d (FP32.product (m.fp.reg a) (m.fp.reg b)) (invalidMul (m.fp.reg a) (m.fp.reg b)))
  | .less d a b => Guard.effect p (fun _ => 0) m.cpu m.fp (.less d a b)
  | .fsw v a k =>
    if Span.normal p (m.cpu.x a+k) 4 then
      some ⟨{m.cpu with pc := m.cpu.pc+2, mem := store32 m.cpu.mem (m.cpu.x a+k) (m.fp.reg v)},m.fp⟩
    else none

def tick (p : Platform) (code : Code) (m : M) : Option M := do
  let w ← code m.cpu.pc
  let i ← decode m.cpu.pc w
  effect p m w i

def run (p : Platform) (code : Code) : Nat → M → Option M
  | 0,m => some m
  | n+1,m => (tick p code m).bind (run p code n)

end GlideRV.Bridge.Glue.Flow.WorkerTime
