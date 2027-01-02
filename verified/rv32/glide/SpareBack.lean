import rv32.glide.SpareReturnProof
open P4
namespace GlideRV.Bridge.Glue.Flow.SpareReturn
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

def back : Slice := ⟨0x40105084,glideApp% 0x40105084 2,glideElf% 0x40105084 2⟩
def backWord := ((Geo.splitWords back.pc back.app).bind (fun xs => xs.head?)).map Prod.snd
def BackInstalled (code : Code) := code back.pc = backWord

theorem back_linked : back.ok 2 = true ∧ backWord = some 0xbf81 ∧
    backWord.bind (Span.parse back.pc) = some (.jump PathCall.entry) := by decide +kernel

def backTick (code : Code) (m : M) : Option M := do
  let w ← code m.cpu.pc
  let .jump to ← Span.parse m.cpu.pc w | none
  return WorkerTime.jump m to

theorem back_run {m : M} {code : Code} (inst : BackInstalled code) (pc : m.cpu.pc = back.pc) :
    backTick code m = some (WorkerTime.jump m PathCall.entry) := by
  unfold backTick
  rw [pc,inst,back_linked.2.1]
  rfl

theorem return_to_path {m : M} {p : Platform} {code : Code}
    (inst : Installed code) (pc : m.cpu.pc = entry) (ok : Mapped p m)
    (saved : load32 m.cpu.mem (m.cpu.x 2+156) = back.pc)
    (backCode : BackInstalled code) (pathCode : PathCall.Installed code) :
    ∃ t a, run p code 13 m = some t ∧ Done m t ∧
      backTick code t = some (WorkerTime.jump t PathCall.entry) ∧
      PathCall.run code 4 (WorkerTime.jump t PathCall.entry) = some a ∧
      PathCall.Entered (WorkerTime.jump t PathCall.entry) a ∧
      a.cpu.x 1 = WorkerTime.entry ∧ a.cpu.x 2 = m.cpu.x 2+160 ∧
      a.cpu.x 10 = m.cpu.x 2+188 ∧
      a.cpu.x 8 = load32 m.cpu.mem (m.cpu.x 2+152) ∧
      a.cpu.mem = memory m := by
  obtain ⟨t,ran,e⟩ := complete inst pc ok
  have loc : t.cpu.pc = back.pc := by rw [e.pc,saved];decide +kernel
  have h := back_run backCode loc
  have j : (WorkerTime.jump t PathCall.entry).cpu.pc = PathCall.entry := rfl
  obtain ⟨ranA,a⟩ := PathCall.complete pathCode j
  refine ⟨t,_,ran,e,h,ranA,a,a.link,?_,?_,?_,?_⟩
  · exact a.stack.trans (e.regs 2)
  · rw [a.pathObject]
    change t.cpu.x 2+28 = _
    rw [e.regs 2]
    change m.cpu.x 2+160+28 = _
    rw [UInt32.add_assoc]
    rfl
  · exact a.field.trans (e.regs 8)
  · exact a.mem.trans e.mem

end GlideRV.Bridge.Glue.Flow.SpareReturn
