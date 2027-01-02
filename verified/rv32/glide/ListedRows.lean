import rv32.glide.ListedStart
open P4
namespace GlideRV.Bridge.Glue.Flow.Listed
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {i : Nat}

def matchesRow (s : State) (i : Nat) :=
  load32 (view s) (UInt32.ofNat (416+40*i)) = selected s
instance (s : State) (i : Nat) : Decidable (matchesRow s i) := by
  unfold matchesRow;infer_instance

structure Running (s : State) (i : Nat) : Prop where
  remaining : i < (count s).toNat
  size : regs s 11 = count s
  id : regs s 12 = selected s
  ptr : regs s 14 = atRow (regs s 18) i
  index : regs s 15 = UInt32.ofNat i

theorem read_row (σ : Nat → W) (inst : Installed code) (map : Access p s)
    (cur : Cursor s i) (cap : (count s).toNat ≤ 12) :
    ∃ t, Walk p σ code s t ∧ Stable s t ∧ Running t i ∧
      t.pc = if matchesRow s i then 0x4010435a else 0x4010434a := by
  let k := UInt32.ofNat (416+40*i)
  let a := Geo.halfReg s 13 (load32 (view s) k)
  let b := {a with pc := if matchesRow s i then 0x4010435a else 0x4010434a}
  have one : Walk p σ code s a := by
    apply step (i:=.load 13 14 0) inst cur.pc (by decide +kernel)
    have addr : s.x 14 = regs s 18+k := cur.ptr
    have read := map.rows i (Nat.lt_of_lt_of_le cur.remaining cap)
    rw [effect,UInt32.add_zero,addr]
    unfold k
    rw [loadWord,ite_eq_right (fun ne => ne read.1),ite_eq_right
      (show ¬p.device _ = true from by rw [read.2.1];decide),ite_eq_left read.2.2,value]
    rfl
  have here : a.pc = 0x40104356 := by change s.pc+2 = _;rw [cur.pc];rfl
  have two : Walk p σ code a b := by
    apply step (i:=.regular (.full (.bne 13 12 1 63 10 1))) inst here (by decide +kernel)
    have cond : (a.x 13 ≠ a.x 12) ↔ ¬matchesRow s i := by
      change (load32 (view s) k ≠ regs s 12) ↔ _
      rw [cur.id];rfl
    simp only [effect,Geo.executeI,exec,here,cond,b]
    by_cases yes : matchesRow s i <;> simp only [yes,not_true_eq_false,not_false_eq_true,
      ↓reduceIte] <;> rfl
  exact ⟨b,one.join two,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,
    ⟨cur.remaining,cur.size,cur.id,cur.ptr,cur.index⟩,rfl⟩

theorem found (p : Platform) (σ : Nat → W) (inst : Installed code)
    (pc : s.pc = 0x4010435a) (cur : Running s i) :
    ∃ t, Walk p σ code s t ∧ Stable s t ∧ t.pc = judgeGate.pc ∧
      regs t 20 = atRow (regs s 18) i := by
  let a := next s 14 40
  let b := next a 20 (regs s 15 * 40)
  let c := next b 20 (regs s 15 * 40+416)
  let d := Short.eval (.add 20 18) c
  let e := {d with pc := judgeGate.pc}
  have one : Walk p σ code s a :=
    step (i:=.regular (.full (.addi 14 0 40))) inst pc (by decide +kernel) rfl
  have two : Walk p σ code a b :=
    step (i:=.regular (.full (.mul 20 15 14))) (pc:=0x4010435e) inst
      (by change s.pc+4 = _;rw [pc];rfl) (by decide +kernel) rfl
  have three : Walk p σ code b c :=
    step (i:=.regular (.full (.addi 20 20 416))) (pc:=0x40104362) inst
      (by change s.pc+4+4 = _;rw [pc];rfl) (by decide +kernel) rfl
  have four : Walk p σ code c d :=
    step (i:=.regular (.half (.add 20 18))) (pc:=0x40104366) inst
      (by change s.pc+4+4+4 = _;rw [pc];rfl) (by decide +kernel) rfl
  have here : d.pc = 0x40104368 := by change s.pc+4+4+4+2 = _;rw [pc];rfl
  have five : Walk p σ code d e := by
    apply step (i:=.relative (0x401040ea-0x40104368)) inst here (by decide +kernel)
    rw [effect,here];rfl
  refine ⟨e,(((one.join two).join three).join four).join five,
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl,?_⟩
  change regs s 15 * 40+416+regs s 18 = _
  rw [cur.index,UInt32.add_comm _ (regs s 18),atRow,UInt32.ofNat_add,UInt32.ofNat_mul,
    UInt32.mul_comm,UInt32.add_comm _ 416];rfl

theorem advance (p : Platform) (σ : Nat → W) (inst : Installed code)
    (pc : s.pc = 0x4010434a) (cur : Running s i) :
    ∃ t, Walk p σ code s t ∧ Stable s t ∧
      (if i+1 = (count s).toNat then t.pc = noTarget.pc else Cursor t (i+1)) := by
  let a := Short.eval (.addi 15 1) s
  let b := next a 14 (regs s 14+40)
  let c := {b with pc := if i+1 = (count s).toNat then noTarget.pc else 0x40104354}
  have one : Walk p σ code s a :=
    step (i:=.regular (.half (.addi 15 1))) inst pc (by decide +kernel) rfl
  have two : Walk p σ code a b :=
    step (i:=.regular (.full (.addi 14 14 40))) (pc:=0x4010434c) inst
      (by change s.pc+2 = _;rw [pc];rfl) (by decide +kernel) rfl
  have here : b.pc = 0x40104350 := by change s.pc+2+4 = _;rw [pc];rfl
  have idx : b.x 15 = UInt32.ofNat (i+1) := by
    change regs s 15 + 1 = _
    rw [cur.index,UInt32.ofNat_add];rfl
  have limit := cur.remaining
  have three : Walk p σ code b c := by
    apply step (i:=.regular (.full (.beq 15 11 0 4 4 0))) inst here (by decide +kernel)
    have n : b.x 11 = count s := cur.size
    have cond : b.x 15 = b.x 11 ↔ i+1 = (count s).toNat := by
      rw [idx,n,←UInt32.toNat_inj,UInt32.toNat_ofNat',Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt limit (UInt32.toNat_lt _))]
    simp only [effect,Geo.executeI,exec,here,cond,c]
    split <;> rfl
  refine ⟨c,(one.join two).join three,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,?_⟩
  split
  · rename_i last
    simp only [c,ite_eq_left last]
  · rename_i more
    refine ⟨by simp only [c,ite_eq_right more],show i+1 < (count s).toNat by omega,
      cur.size,cur.id,?_,idx⟩
    change regs s 14+40 = atRow (regs s 18) (i+1)
    rw [cur.ptr,atRow,atRow,UInt32.add_assoc,Nat.mul_add,Nat.mul_one,←Nat.add_assoc,
      UInt32.ofNat_add _ 40];rfl

end GlideRV.Bridge.Glue.Flow.Listed
