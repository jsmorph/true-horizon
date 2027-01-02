import rv32.glide.GuardMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.Guard
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def words := (Geo.splitWords judgeGate.pc judgeGate.app).getD [] ++
  (Geo.splitWords noTarget.pc noTarget.app).getD []
def image : Code := fun pc => words.lookup pc
def Installed (code : Code) := ∀ pc w, image pc = some w → code pc = some w

def dest : List (Fin 32) := [14,13,12,31,30,29,28,17,16,10]

def loads : List (W × Op') :=
  dest.zipIdx.map fun (d,i) => (0x40104104+UInt32.ofNat (4*i),
    .plain (.full (.lw d 20 (P4.field 4096 (4*i)))))

def schedule : List (W × Op') := [
  (0x401040ea,.plain (.full (.lui 15 0x401e1))),
  (0x401040ee,.flw 15 15 (sext 12 0xd0c)),
  (0x401040f2,.flw 14 20 12),(0x401040f6,.less 15 15 14),
  (0x401040fa,.plain (.full (.beq 15 0 0 22 15 0))),
  (0x401040fe,.plain (.half (.li 15 1))),(0x40104100,.sb 15 27 898)] ++ loads ++ [
  (0x401043d8,.sb 0 27 898),(0x401043dc,.plain (.full (.jal 0 1 753 0 255)))]

theorem linked : judgeGate.ok 66 = true ∧ noTarget.ok 8 = true ∧ boundary.ok 4 = true ∧
    boundary.word = some 0xc7afc800 ∧ words.map Prod.fst = schedule.map Prod.fst ∧
    schedule.all (fun op => decide ((image op.1).bind decodeOp = some op.2)) = true := by
  decide +kernel

variable {f g : FP}

theorem step {pc : W} {i : Op'} (inst : Installed code) (loc : s.pc = pc)
    (op : (pc,i) ∈ schedule) (out : effect p σ s f i = some ⟨t,g⟩) :
    Steps p σ code ⟨s,f⟩ ⟨t,g⟩ 1 := by
  have yes := List.all_eq_true.mp linked.2.2.2.2.2 _ op
  have dec : (image pc).bind decodeOp = some i := of_decide_eq_true yes
  have good : (code s.pc).bind decodeOp = some i := by
    rw [loc]
    cases e : image pc with
    | none => rw [e] at dec;contradiction
    | some w => rw [inst pc w e];rw [e] at dec;exact dec
  change (tick p σ code ⟨s,f⟩).bind _ = _
  simp only [tick,good,Option.bind_some,out];rfl

def ByteAccess (p : Platform) (a : W) := p.normal a = true ∧ p.device a = false

structure Access (p : Platform) (s : State) : Prop where
  limit : Stream.Readable p boundary.pc
  bits : some (load32 s.mem boundary.pc) = boundary.word
  byte : ByteAccess p (regs s 27+898)
  fields : ∀ k : Nat, k % 4 = 0 → k+4 ≤ 960 → Stream.Readable p (regs s 18+UInt32.ofNat k)

theorem clear (σ : Nat → W) (f : FP) (inst : Installed code)
    (pc : s.pc = noTarget.pc) (write : ByteAccess p (regs s 27+898)) :
    Steps p σ code ⟨s,f⟩ ⟨{s with pc := 0x401039be,mem := flag s 0},f⟩ 2 := by
  let t := {s with pc := 0x401043dc,mem := flag s 0}
  have one : Steps p σ code ⟨s,f⟩ ⟨t,f⟩ 1 := by
    apply step (i:=.sb 0 27 898) inst pc (by decide +kernel)
    have mem : ByteAccess p (s.x 27+898) := write
    simp only [effect,mem.1,mem.2,Bool.not_false,Bool.and_self,↓reduceIte,byte,pc]
    rfl
  have two : Steps p σ code ⟨t,f⟩ ⟨{s with pc := 0x401039be,mem := flag s 0},f⟩ 1 :=
    by
      apply step (i:=.plain (.full (.jal 0 1 753 0 255))) (pc:=0x401043dc) inst rfl (by decide +kernel)
      have here : t.pc+jOffset 1 753 0 255 = 0x401039be := by
        change (0x401043dc:W)+jOffset 1 753 0 255 = _
        decide +kernel
      rw [effect,Geo.executeI,exec,here];rfl
  exact one.join two

end GlideRV.Bridge.Glue.Flow.Guard
