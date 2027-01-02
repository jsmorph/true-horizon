import rv32.glide.ScoreABI
import rv32.glide.WorkerTimeProof
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerScore
set_option maxHeartbeats 8000000
set_option maxRecDepth 65000

abbrev M := WorkerTime.M
abbrev R := Fin 32

def entry : W := 0x40104dc2
def rom : W := 0x4fc007c0
def returnPC : W := 0x40104de0
def exit : W := 0x40104bce
def main : Slice := ⟨entry,glideApp% 0x40104dc2 78,glideElf% 0x40104dc2 78⟩
def tail : Slice := ⟨0x40104bbc,glideApp% 0x40104bbc 18,glideElf% 0x40104bbc 18⟩
def twoThousand : Slice := ⟨0x401e0ae8,glideApp% 0x401e0ae8 4,dataWord% 0x401e0ae8⟩
def thousand : Slice := ⟨0x401e0a10,glideApp% 0x401e0a10 4,dataWord% 0x401e0a10⟩
def absent : Slice := ⟨0x401e0d04,glideApp% 0x401e0d04 4,dataWord% 0x401e0d04⟩

inductive Op where
  | ordinary (op : WorkerTime.Op)
  | auipc (d : R) (k : W)
  | jalr (d a : R) (k : W)
  deriving DecidableEq

def decode (pc w : W) : Option Op := do
  if w%4 == 3 then
    match P4.decode w with
    | some (.auipc d k) => return .auipc d (UInt32.ofNat (4096*k.val))
    | some (.jalr d a k) => return .jalr d a (sext 12 k.val)
    | _ => pure ()
  return .ordinary (← WorkerTime.decode pc w)

def words := ((Geo.splitWords entry main.app).getD []) ++
    ((Geo.splitWords tail.pc tail.app).getD [])
def image : Code := fun pc => words.lookup pc
def Installed (code : Code) := ∀ pc w, image pc = some w → code pc = some w

def schedule : List (W × Op) :=
  [(entry,.ordinary (.ordinary (.assign 8 (.read 2 104 4)))),
   (0x40104dc4,.ordinary (.ordinary (.branch .eq 8 0 0x40104e06))),
   (0x40104dc6,.ordinary (.ordinary (.assign 10 (.inc 0 0x88ca7000)))),
   (0x40104dca,.ordinary (.ordinary (.assign 10 (.inc 10 0xfffffc00)))),
   (0x40104dce,.ordinary (.ordinary (.assign 10 (.add 10 8)))),
   (0x40104dd0,.ordinary (.ordinary (.assign 11 (.sltu 10 8)))),
   (0x40104dd4,.ordinary (.ordinary (.assign 18 (.read 2 108 4)))),
   (0x40104dd6,.ordinary (.ordinary (.assign 11 (.inc 11 0xffffffff)))),
   (0x40104dd8,.auipc 1 0x0fafc000),
   (0x40104ddc,.jalr 1 1 0xfffff9e8),
   (returnPC,.ordinary (.ordinary (.assign 15 (.inc 0 0x401e1000)))),
   (0x40104de4,.ordinary (.ordinary (.flw 13 20 0xfffffae8))),
   (0x40104de8,.ordinary (.cvt 15 18)),
   (0x40104dec,.ordinary (.ordinary (.flw 14 15 0xfffffa10))),
   (0x40104df0,.ordinary (.divide 10 10 13)),
   (0x40104df4,.ordinary (.ordinary (.assign 15 (.sltu 0 18)))),
   (0x40104df8,.ordinary (.ordinary (.assign 20 (.read 2 136 4)))),
   (0x40104dfa,.ordinary (.ordinary (.assign 18 (.read 2 144 4)))),
   (0x40104dfc,.ordinary (.ordinary (.assign 21 (.read 2 132 4)))),
   (0x40104dfe,.ordinary (.ordinary (.assign 22 (.read 2 128 4)))),
   (0x40104e00,.ordinary (.divide 15 15 14)),
   (0x40104e04,.ordinary (.ordinary (.jump 0x40104bcc))),
   (0x40104e06,.ordinary (.ordinary (.assign 18 (.read 2 144 4)))),
   (0x40104e08,.ordinary (.ordinary (.assign 20 (.read 2 136 4)))),
   (0x40104e0a,.ordinary (.ordinary (.assign 21 (.read 2 132 4)))),
   (0x40104e0c,.ordinary (.ordinary (.assign 22 (.read 2 128 4)))),
   (0x40104e0e,.ordinary (.ordinary (.jump 0x40104bbc))),
   (0x40104bbc,.ordinary (.ordinary (.move 15 0))),
   (0x40104bc0,.ordinary (.ordinary (.assign 15 (.inc 0 0x401e1000)))),
   (0x40104bc4,.ordinary (.ordinary (.flw 10 15 0xfffffd04))),
   (0x40104bc8,.ordinary (.ordinary (.assign 8 (.inc 0 0)))),
   (0x40104bca,.ordinary (.ordinary (.assign 15 (.inc 0 0)))),
   (0x40104bcc,.ordinary (.ordinary (.put 8 9 12 4)))]

theorem linked : main.ok 78 = true ∧ tail.ok 18 = true ∧
    twoThousand.ok 4 = true ∧ thousand.ok 4 = true ∧ absent.ok 4 = true ∧
    twoThousand.word = some 0x44fa0000 ∧ thousand.word = some 0x447a0000 ∧
    absent.word = some 0xc7c34f80 ∧ words.map Prod.fst = schedule.map Prod.fst ∧
    schedule.all (fun row => decide ((image row.1).bind (decode row.1) = some row.2)) = true := by
  decide +kernel

def linkedWords : List (W × W) :=
  [(entry,0x5426),(0x40104dc4,0xc029),(0x40104dc6,0x88ca7537),
   (0x40104dca,0xc0050513),(0x40104dce,0x9522),(0x40104dd0,0x008535b3),
   (0x40104dd4,0x5936),(0x40104dd6,0x15fd),(0x40104dd8,0x0fafc097),
   (0x40104ddc,0x9e8080e7),(returnPC,0x401e17b7),(0x40104de4,0xae8a2687),
   (0x40104de8,0xd01977d3),(0x40104dec,0xa107a707),(0x40104df0,0x18d57553),
   (0x40104df4,0x012037b3),(0x40104df8,0x4a2a),(0x40104dfa,0x494a),
   (0x40104dfc,0x4a9a),(0x40104dfe,0x4b0a),(0x40104e00,0x18e7f7d3),
   (0x40104e04,0xb3e1),(0x40104e06,0x494a),(0x40104e08,0x4a2a),
   (0x40104e0a,0x4a9a),(0x40104e0c,0x4b0a),(0x40104e0e,0xb37d),
   (0x40104bbc,0xf00007d3),(0x40104bc0,0x401e17b7),(0x40104bc4,0xd047a507),
   (0x40104bc8,0x4401),(0x40104bca,0x4781),(0x40104bcc,0xc4c0)]
theorem exactWords : words = linkedWords := by decide +kernel
theorem lookupWord (pc : W) : image pc = linkedWords.lookup pc := by
  unfold image
  rw [exactWords]

-- This finite decoder check consumes the literal instruction list whose
-- equality to both actual file views is separately kernel-checked.
theorem decoded : schedule.all (fun row => decide ((linkedWords.lookup row.1).bind (decode row.1) = some row.2)) = true := by
  decide +kernel

theorem lookupOp {pc w : W} {op : Op} (row : (pc,op) ∈ schedule)
    (word : linkedWords.lookup pc = some w) : decode pc w = some op := by
  have h := of_decide_eq_true (List.all_eq_true.mp decoded _ row)
  change (linkedWords.lookup pc).bind (decode pc) = some op at h
  rw [word] at h
  exact h

def effect (p : Platform) (m : M) (w : W) : Op → Option M
  | .ordinary op => WorkerTime.effect p m w op
  | .auipc d k => some (WorkerTime.set m d (m.cpu.pc+k) 4)
  | .jalr d a k => some (WorkerTime.jump (WorkerTime.set m d (m.cpu.pc+4) 4)
      ((m.cpu.x a+k) &&& 0xfffffffe))

def tick (p : Platform) (code : Code) (m : M) : Option M := do
  let w ← code m.cpu.pc
  let op ← decode m.cpu.pc w
  effect p m w op

def run (p : Platform) (code : Code) : Nat → M → Option M
  | 0,m => some m
  | n+1,m => (tick p code m).bind (run p code n)

def Steps (p : Platform) (code : Code) (a b : M) (n : Nat) := run p code n a = some b

theorem Steps.join {p : Platform} {code : Code} {a b c : M} {n k : Nat}
    (h : Steps p code a b n) (j : Steps p code b c k) : Steps p code a c (n+k) := by
  unfold Steps at *
  induction n generalizing a with
  | zero => rw [Nat.zero_add];cases Option.some.inj h;exact j
  | succ n ih =>
    rw [run] at h
    rw [Nat.succ_add,run]
    cases e : tick p code a with
    | none => rw [e] at h;contradiction
    | some b => rw [e] at h;exact ih h

theorem fetched {p : Platform} {code : Code} {m t : M} {pc w : W} {op : Op}
    (inst : Installed code) (loc : m.cpu.pc = pc) (word : linkedWords.lookup pc = some w)
    (row : (pc,op) ∈ schedule) (step : effect p m w op = some t) : Steps p code m t 1 := by
  have h := lookupOp row word
  have installed := inst pc w ((lookupWord pc).trans word)
  unfold Steps run tick
  rw [loc,installed]
  simp only [Option.bind_eq_bind,Option.bind,h,step,run]

end GlideRV.Bridge.Glue.Flow.WorkerScore
