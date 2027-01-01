import rv32.glide.Regions
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

-- Project away writes to dead registers. Keep every control transfer
-- and store, and the load and arithmetic inputs to their addresses.
def visible : Op → Bool
  | .same => false
  | .other d | .add d _ _ | .sum d _ _ | .load d _ _ _ => [1,2,8,9,10].contains d
  | _ => true

def readLive (s : Slice) := (listing s).map fun ops =>
  (ops.map Prod.snd).filter visible

-- Values supplied by the floating unit, and the result of FLT.S.
-- The memory effects of Ask::path are parameterized separately.
structure Values where
  feet : W
  along : W
  ground : W
  seconds : W
  scratch : Bytes

def patch (m : Bytes) (a x : W) (n : Nat) : Bytes := fun i =>
  if (i-a).toNat < n then (x >>> ((i-a)*8)).toUInt8 else m i

-- ABI footprint for the call at 0x40104fdc. Caller scratch below sp,
-- the 84-byte Path result and storage outside this caller's live
-- stack interval may change arbitrarily. No Path value is assumed.
def callMemory (m next : Bytes) (sp arg : W) : Bytes := fun a =>
  if (a-sp).toNat < 416 ∧ 84 ≤ (a-arg).toNat then m a else next a

structure ReturnPlan where
  ra1 : W
  owner : W
  feet : W
  along : W
  ground : W
  pop1 : W
  path : W
  ra2 : W
  seconds : W
  result : W
  pop2 : W
  deriving DecidableEq, Repr

-- This grammar accepts both arms of the time branch. Offsets of all
-- live stack accesses, member stores and stack pops come from the image.
def plan : Option ReturnPlan := do
  let [.load 1 2 a 4,.load 8 2 b 4,.floatStore 10 9 x,.floatStore 15 9 y,
       .put 15 9 z 1,.add 10 9 0,.load 9 2 _ 4,.add 2 2 i,.ret] ← readLive leaveSpare | none
  let [.jump j] ← readLive backToJudge | none
  let [.add 10 2 k,.call dest,.test 0 15 0 target] ← readLive speed | none
  let [] ← readLive finiteTime | none
  let [.jump join] ← readLive infiniteTime | none
  let [.load 1 2 c 4,.floatStore 15 8 u,.add 10 8 0,.load 8 2 d 4,
       .load 9 2 _ 4,.add 2 2 l,.ret] ← readLive leaveJudge | none
  guard (leaveSpare.pc == 0x40104bce && j == speed.pc && dest == 0x4001e34e &&
    speed.pc+UInt32.ofNat speed.app.length == finiteTime.pc && target == infiniteTime.pc &&
    finiteTime.pc+UInt32.ofNat finiteTime.app.length == leaveJudge.pc && join == leaveJudge.pc)
  return ⟨a,b,x,y,z,i,k,c,u,d,l⟩

-- Also pin the branch register, the call argument, and
-- the exact locations of all branches. No branch can skip an earlier
-- effect or land inside an instruction.
theorem return_code : plan = some ⟨156,152,0,4,8,160,28,204,28,200,208⟩ ∧
    backToJudge.pc = 0x40105084 ∧
    (listing speed).bind (·.getLast?) = some (0x40104ffe,.test 0 15 0 0x4010504e) ∧
    (listing speed).bind (fun xs => xs[3]?) = some (0x40104fdc,.call 0x4001e34e) ∧
    (listing speed).bind (fun xs => xs[11]?) = some (0x40104ffa,.other 15) ∧
    (listing leaveSpare).bind (·.getLast?) = some (0x40104be8,.ret) ∧
    (listing leaveJudge).bind (·.getLast?) = some (0x4010503a,.ret) := by decide +kernel

def returnPC (listed : Bool) : W := if listed then 0x4010567c else 0x40105b10
def row (sp : W) (listed : Bool) : W := sp+368+if listed then 168 else 112

def saveSpare (m : Bytes) (ptr : W) (v : Values) (x y z : W) :=
  patch (store32 (store32 m (ptr+x) v.feet) (ptr+y) v.along) (ptr+z) v.ground 1

-- Integer projection at copy entry. Only x2, x8, PC and memory are
-- consumed by the copy theorem. All other registers are unconstrained.
def finish (rest : State) (sp dest pc : W) (mem : Bytes) : State :=
  { (rest.setX 2 sp).setX 8 dest with pc, mem }

def resume (r : ReturnPlan) (sp ptr : W) (m : Bytes) (v : Values) (rest : State) :
    Option State := do
  let ret := load32 m (sp+r.ra1)
  let field := load32 m (sp+r.owner)
  let m := saveSpare m ptr v r.feet r.along r.ground
  let sp := sp+r.pop1
  guard (ret &&& 0xfffffffe == backToJudge.pc)
  let m := callMemory m v.scratch sp (sp+r.path)
  -- FLT.S can choose either branch. Only fa5 differs, and its stored
  -- bits are arbitrary in both cases. Both joins are checked above.
  let ret := load32 m (sp+r.ra2)
  let m := store32 m (field+r.seconds) v.seconds
  let out := load32 m (sp+r.result)
  return finish rest (sp+r.pop2) out (ret &&& 0xfffffffe) m

def execute (sp ptr : W) (m : Bytes) (v : Values) (rest : State) :=
  plan.bind (fun r => resume r sp ptr m v rest)

theorem delta (a b c : W) : a+b-(a+c) = b-c := by
  have eq : b-c+(a+c) = a+b := by
    rw [UInt32.add_comm a c,←UInt32.add_assoc,UInt32.sub_add_cancel,UInt32.add_comm]
  rw [←eq,UInt32.add_sub_cancel]

end GlideRV.Bridge.Glue.Flow
