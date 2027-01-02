import rv32.glide.GeoMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000

def region : Slice := ⟨0x40104064,glideApp% 0x40104064 134,glideElf% 0x40104064 134⟩
def low : Slice := ⟨0x401e0270,glideApp% 0x401e0270 4,dataWord% 0x401e0270⟩
def high : Slice := ⟨0x401e0274,glideApp% 0x401e0274 4,dataWord% 0x401e0274⟩

-- Decode at every instruction start, including unaligned long calls.
-- No trailing fragment or overlapping instruction is permitted.
def splitWords (pc : W) : List UInt8 → Option (List (W × W))
  | [] => some []
  | l::h::xs => do
    let a := l.toUInt32 + h.toUInt32*256
    if l.toNat%4 != 3 then return (pc,a) :: (← splitWords (pc+2) xs)
    match xs with
    | j::k::ys =>
      let w := a+j.toUInt32*65536+k.toUInt32*16777216
      return (pc,w) :: (← splitWords (pc+4) ys)
    | _ => none
  | _ => none

def words := (splitWords region.pc region.app).getD []
def image : Code := fun pc => words.lookup pc
def Loaded (code : Code) := ∀ pc w, image pc = some w → code pc = some w

def schedule : List (W × I) := [
  (0x40104064,.lbu 15 18 896),(0x40104068,.full (.beq 15 0 0 22 3 0)),
  (0x4010406c,.full (.lw 12 27 872)),(0x40104070,.full (.lw 13 27 876)),
  (0x40104074,.full (.lw 10 18 904)),(0x40104078,.full (.lw 11 18 908)),
  (0x4010407c,.full (.lui 25 0x80000)),(0x40104080,.half (.addi 25 63)),
  (0x40104082,.full (.auipc 1 0xfafd)),(0x40104086,.full (.jalr 1 1 0x82a)),
  (0x4010408a,.full (.lui 15 0x401e0)),(0x4010408e,.full (.and 11 11 25)),
  (0x40104092,.full (.lw 20 15 624)),(0x40104096,.full (.lw 21 15 628)),
  (0x4010409a,.save 10 64),(0x4010409c,.save 11 68),
  (0x4010409e,.stack 10 64),(0x401040a0,.stack 11 68),
  (0x401040a2,.half (.mv 12 20)),(0x401040a4,.half (.mv 13 21)),
  (0x401040a6,.full (.auipc 1 0xfafc)),(0x401040aa,.full (.jalr 1 1 0x7fa)),
  (0x401040ae,.full (.bge 10 0 0 20 0 0)),
  (0x401040b2,.full (.lw 12 27 880)),(0x401040b6,.full (.lw 13 27 884)),
  (0x401040ba,.full (.lw 10 18 912)),(0x401040be,.full (.lw 11 18 916)),
  (0x401040c2,.full (.auipc 1 0xfafc)),(0x401040c6,.full (.jalr 1 1 0x7ea)),
  (0x401040ca,.full (.and 11 11 25)),(0x401040ce,.save 10 72),(0x401040d0,.save 11 76),
  (0x401040d2,.stack 10 72),(0x401040d4,.stack 11 76),
  (0x401040d6,.half (.mv 12 20)),(0x401040d8,.half (.mv 13 21)),
  (0x401040da,.full (.auipc 1 0xfafc)),(0x401040de,.full (.jalr 1 1 0x7c6)),
  (0x401040e2,.full (.bge 10 0 0 18 6 0)),(0x401040e6,.full (.addi 20 18 920))]

def decodeAt (entry : W × I) : Bool :=
  entry.1 != subAddress && entry.1 != lessAddress &&
    decide ((image entry.1).bind decodeI = some entry.2)

theorem linked :
    region.ok 134 = true ∧ low.ok 4 = true ∧ high.ok 4 = true ∧
    low.word = some tolerance.lo ∧ high.word = some tolerance.hi ∧
    low.pc = constant ∧ high.pc = constant+4 ∧
    (words.map Prod.fst) = schedule.map Prod.fst ∧ schedule.all decodeAt = true := by
  decide +kernel

theorem instruction {code : Code} {a : W} {i : I} (loaded : Loaded code)
    (loc : (a,i) ∈ schedule) :
    (a ≠ subAddress ∧ a ≠ lessAddress) ∧ (code a).bind decodeI = some i := by
  have h := List.all_eq_true.mp linked.2.2.2.2.2.2.2.2 _ loc
  simp only [decodeAt,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
  obtain ⟨site,op⟩ := h
  refine ⟨site,?_⟩
  cases eq : image a with
  | none => rw [eq] at op;contradiction
  | some w => rw [loaded a w eq];rw [eq] at op;exact op

theorem atPC {p σ code lib} {s t : State} {a : W} {i : I}
    (loaded : Loaded code) (pc : s.pc = a) (loc : (a,i) ∈ schedule)
    (step : executeI p σ s i = some t) : Steps p σ code lib s t 1 := by
  obtain ⟨site,op⟩ := instruction loaded loc
  exact singleI (by rw [pc];exact site) (i:=i) (by rw [pc];exact op) step

end GlideRV.Bridge.Glue.Flow.Geo
