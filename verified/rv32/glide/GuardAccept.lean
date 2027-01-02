import rv32.glide.GuardLoad
open P4
namespace GlideRV.Bridge.Glue.Flow.Guard
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def Contents (s t : State) :=
  ∀ d i, (d,i) ∈ dest.zipIdx → t.x d = load32 t.mem (regs s 20+UInt32.ofNat (4*i))

theorem admit_field (σ : Nat → W) (f : FP) (inst : Installed code) (read : ReadTen p s)
    (pc : s.pc = 0x401040fe) (write : ByteAccess p (regs s 27+898)) :
    ∃ t, Steps p σ code ⟨s,f⟩ ⟨t,f⟩ 12 ∧ t.pc = readPC false ∧ Geo.Fixed s t ∧
      regs t 20 = regs s 20 ∧ t.mem = flag s 1 ∧ Contents s t := by
  let a := Short.eval (.li 15 1) s
  let b := {a with pc := 0x40104104,mem := flag s 1}
  have one : Steps p σ code ⟨s,f⟩ ⟨a,f⟩ 1 :=
    step (i:=.plain (.half (.li 15 1))) inst pc (by decide +kernel) rfl
  have here : a.pc = 0x40104100 := by change s.pc+2 = _;rw [pc];rfl
  have two : Steps p σ code ⟨a,f⟩ ⟨b,f⟩ 1 := by
    apply step (i:=.sb 15 27 898) inst here (by decide +kernel)
    have mem : ByteAccess p (a.x 27+898) := write
    simp only [effect,mem.1,mem.2,Bool.not_false,Bool.and_self,↓reduceIte,byte,here]
    rfl
  obtain ⟨run,pos,stable,ptr⟩ := copy (s:=b) σ f inst rfl read
  have fixed : Geo.Fixed s b := ⟨rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨loaded b,(one.join two).join run,pos,fixed.join stable.toFixed,ptr,stable.mem,?_⟩
  intro d i op
  rw [stable.mem]
  exact words_loaded b op

structure Outcome (s t : State) (accepted : Bool) : Prop where
  stable : Geo.Fixed s t
  pointer : regs t 20 = regs s 20
  stored : t.mem = flag s (if accepted then 1 else 0)
  pc : t.pc = if accepted then readPC false else 0x401039be
  values : accepted → Contents s t

theorem evaluate (σ : Nat → W) (f : FP) (inst : Installed code) (pc : s.pc = judgeGate.pc)
    (map : Access p s) (ten : ReadTen p s) :
    ∃ t, Steps p σ code ⟨s,f⟩ ⟨t,report f (raw s)⟩ (if visibleHeight (raw s) then 17 else 7) ∧
      Outcome s t (visibleHeight (raw s)) := by
  have word : Stream.Readable p (regs s 20+12) := ten 3 (by decide)
  obtain ⟨a,steps,fixed,ptr,pos⟩ := test σ f inst pc map.limit map.bits word
  have write : ByteAccess p (regs a 27+898) := by rw [fixed.pane];exact map.byte
  have store (x : W) : flag a x = flag s x := by rw [flag,flag,fixed.mem,fixed.pane]
  cases h : visibleHeight (raw s)
  · simp only [h,Bool.false_eq_true,↓reduceIte] at pos
    refine ⟨{a with pc := 0x401039be,mem := flag a 0},steps.join (clear σ _ inst pos write),
      ⟨fixed.sp,fixed.clock,fixed.data,fixed.count,fixed.pane⟩,ptr,store 0,rfl,by simp⟩
  · simp only [h,↓reduceIte] at pos
    have read : ReadTen p a := by rw [ReadTen,ptr];exact ten
    obtain ⟨t,rest,loc,keep,whereAt,m,values⟩ := admit_field σ (report f (raw s)) inst read pos write
    refine ⟨t,steps.join rest,fixed.toFixed.join keep,whereAt.trans ptr,m.trans (store 1),loc,?_⟩
    intro _ d i op
    rw [←ptr]
    exact values d i op

end GlideRV.Bridge.Glue.Flow.Guard
