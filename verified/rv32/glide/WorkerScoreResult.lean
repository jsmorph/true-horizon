import rv32.glide.WorkerScoreZero
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerScore
set_option maxHeartbeats 8000000
set_option maxRecDepth 65000

def feetValue (x : W) := FP32.quotient x 0x44fa0000
def alongValue (x : W) := FP32.quotient (FP32.fromNat x.toNat) 0x447a0000
def groundValue (x : W) := P4.flag (decide ((0 : W) < x))

structure Result (m t : M) (word feet distance ground : W) : Prop where
  pc : t.cpu.pc = exit
  stack : t.cpu.x 2 = m.cpu.x 2
  owner : t.cpu.x 9 = m.cpu.x 9
  feet : t.fp.reg 10 = feet
  distance : t.fp.reg 15 = distance
  ground : t.cpu.x 15 = ground
  codeWord : t.cpu.x 8 = word
  memory : t.cpu.mem = store32 m.cpu.mem (m.cpu.x 9+12) word
  s2 : t.cpu.x 18 = load32 m.cpu.mem (m.cpu.x 2+144)
  s4 : t.cpu.x 20 = load32 m.cpu.mem (m.cpu.x 2+136)
  s5 : t.cpu.x 21 = load32 m.cpu.mem (m.cpu.x 2+132)
  s6 : t.cpu.x 22 = load32 m.cpu.mem (m.cpu.x 2+128)

theorem patchWord (mem : Bytes) (a v : W) : patch mem a v 4 = store32 mem a v := by
  funext b
  simp only [patch,store32,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]

theorem mature_feet (m : M) : (mature m).fp.reg 10 = feetValue (m.fp.reg 10) := by
  simp only [mature,feetValue,WorkerTime.div,WorkerTime.flw,WorkerTime.set,WorkerTime.cvt,
    WorkerTime.jump,readStack,storeScore,WorkerTime.arithmetic,Clamp.put,Fin.reduceEq,↓reduceIte]
theorem mature_distance (m : M) : (mature m).fp.reg 15 = alongValue (m.cpu.x 18) := by
  simp only [mature,alongValue,WorkerTime.div,WorkerTime.flw,WorkerTime.set,WorkerTime.cvt,
    WorkerTime.jump,readStack,storeScore,WorkerTime.arithmetic,Clamp.put,Fin.reduceEq,↓reduceIte]
  rfl
theorem mature_ground (m : M) : (mature m).cpu.x 15 = groundValue (m.cpu.x 18) := by
  unfold mature groundValue
  rfl
theorem mature_memory (m : M) : (mature m).cpu.mem = store32 m.cpu.mem (m.cpu.x 9+12) (m.cpu.x 8) :=
  patchWord _ _ _

theorem mature_result (m : M) :
    Result m (mature m) (m.cpu.x 8) (feetValue (m.fp.reg 10))
      (alongValue (m.cpu.x 18)) (groundValue (m.cpu.x 18)) :=
  ⟨rfl,rfl,rfl,mature_feet m,mature_distance m,mature_ground m,rfl,mature_memory m,rfl,rfl,rfl,rfl⟩

theorem empty_result (m : M) : Result m (emptyTail m) 0 0xc7c34f80 0 0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,patchWord _ _ _,rfl,rfl,rfl,rfl⟩

-- External conversion contract at the real ROM target. The actual ROM
-- implementation is not represented by this structure. Only the ABI
-- preserved live registers and precisely rounded return value enter the
-- score-tail theorem; ROM memory is otherwise an explicit input.
structure Converted (a b : M) : Prop where
  pc : b.cpu.pc = returnPC
  stack : b.cpu.x 2 = a.cpu.x 2
  owner : b.cpu.x 9 = a.cpu.x 9
  score : b.cpu.x 8 = a.cpu.x 8
  along : b.cpu.x 18 = a.cpu.x 18
  base : b.cpu.x 20 = a.cpu.x 20
  conversion : b.fp.reg 10 = FP32.fromInt (ScoreABI.signedPair (a.cpu.x 10) (a.cpu.x 11))

def feetOf (x : W) := if x = 0 then 0xc7c34f80 else
  feetValue (FP32.fromInt ((x.toNat : Int)-2000000000))

theorem converted_result {a b m : M} (args : Args m a) (rom : Converted a b) :
    b.fp.reg 10 = FP32.fromInt ((m.cpu.x 8).toNat - (2000000000 : Int)) := by
  rw [rom.conversion,args.signedArg]

end GlideRV.Bridge.Glue.Flow.WorkerScore
