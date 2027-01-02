import rv32.glide.ClampMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.Clamp
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def source (s : State) := load32 s.mem (regs s 20+28)

structure Access (p : Platform) (s : State) : Prop where
  literal : Stream.Readable p cap.pc
  value : some (load32 s.mem cap.pc) = cap.word
  seconds : Stream.Readable p (regs s 20+28)

def output (f : Guard.FP) (raw : W) : Guard.FP :=
  {reg := fun i => if i = 15 then clamp raw else if i = 14 then 0 else if i = 13 then limit else f.reg i,
   invalid := f.invalid || signaling raw}

def after (f : Guard.FP) (raw : W) :=
  let fp := put (put (put f 13 limit) 15 raw) 14 0
  select (select fp true 15 15 13) false 15 15 14

theorem fp_result (f : Guard.FP) (x : W) : after f x = output f x := by
  have clean : signaling (pick true x limit) = false := by
    have cap : signaling limit = false := by decide +kernel
    by_cases h : Guard.nan x = true
    · rw [pick,ite_eq_left h,ite_eq_right (by decide +kernel)];exact cap
    have ok : signaling x = false := by simp [signaling,Bool.eq_false_iff.mpr h]
    rw [pick,ite_eq_right h,ite_eq_right (by decide +kernel)]
    split
    · exact ok
    · exact cap
  change (⟨fun i => if i = 15 then pick false (pick true x limit) 0
      else if i = 15 then pick true x limit else if i = 14 then 0
      else if i = 15 then x else if i = 13 then limit else f.reg i,
    f.invalid || signaling x || signaling limit || signaling (pick true x limit) || signaling 0⟩ :
      Guard.FP) = _
  rw [exact_clamp,clean,show signaling limit = false by decide +kernel,
    show signaling 0 = false by decide +kernel]
  simp only [Bool.or_false,output]
  congr 1
  funext i
  by_cases hi : i = 15 <;> simp only [hi,↓reduceIte]

-- The compiler also leaves the base of the literal page in x15.
def called (s : State) := arguments s s.mem

theorem setup (σ : Nat → W) (f : Guard.FP) (inst : Installed code)
    (pc : s.pc = stop) (ok : Access p s) :
    Steps p σ code ⟨s,f⟩ ⟨called s,output f (source s)⟩ 10 := by
  let a := next s 15 0x401e1000
  let b := {a with pc := a.pc+4}
  let c := {b with pc := b.pc+4}
  let d := {c with pc := c.pc+4}
  let e := Short.eval (.li 12 0) d
  let h := {e with pc := e.pc+4}
  let i := Short.eval (.li 11 1) h
  let j := next i 21 (regs s 27+1144)
  let k := {j with pc := j.pc+4}
  let f1 := put f 13 limit
  let f2 := put f1 15 (source s)
  let f3 := put f2 14 0
  let f4 := select f3 true 15 15 13
  let f5 := after f (source s)
  have one : Steps p σ code ⟨s,f⟩ ⟨a,f⟩ 1 :=
    step (i:=.plain (.plain (.full (.lui 15 0x401e1)))) inst pc (by decide +kernel) rfl
  have two : Steps p σ code ⟨a,f⟩ ⟨b,f1⟩ 1 := by
    apply step (pc:=0x401042b2) (i:=.plain (.flw 13 15 288)) inst
      (by change s.pc+4 = _;rw [pc];rfl) (by decide +kernel)
    have loc : a.x 15+288 = cap.pc := rfl
    have read := ok.literal
    rw [effect,Guard.effect,loc,loadWord,ite_eq_right (fun ne => ne read.1),ite_eq_right
      (show ¬p.device _ = true from by rw [read.2.1];decide),ite_eq_left read.2.2,
      show load32 a.mem cap.pc = limit from Option.some.inj (ok.value.trans linked.2.2.1)]
    rfl
  have three : Steps p σ code ⟨b,f1⟩ ⟨c,f2⟩ 1 := by
    apply step (pc:=0x401042b6) (i:=.plain (.flw 15 20 28)) inst
      (by change s.pc+4+4 = _;rw [pc];rfl) (by decide +kernel)
    have read : Stream.Readable p (b.x 20+28) := ok.seconds
    rw [effect,Guard.effect,loadWord,ite_eq_right (fun ne => ne read.1),ite_eq_right
      (show ¬p.device _ = true from by rw [read.2.1];decide),ite_eq_left read.2.2]
    rfl
  have four : Steps p σ code ⟨c,f2⟩ ⟨d,f3⟩ 1 :=
    step (pc:=0x401042ba) (i:=.move true 14 0) inst
      (by change s.pc+4+4+4 = _;rw [pc];rfl) (by decide +kernel) rfl
  have five : Steps p σ code ⟨d,f3⟩ ⟨e,f3⟩ 1 :=
    step (pc:=0x401042be) (i:=.plain (.plain (.half (.li 12 0)))) inst
      (by change s.pc+4+4+4+4 = _;rw [pc];rfl) (by decide +kernel) rfl
  have six : Steps p σ code ⟨e,f3⟩ ⟨h,f4⟩ 1 :=
    step (pc:=0x401042c0) (i:=.select true 15 15 13) inst
      (by change s.pc+4+4+4+4+2 = _;rw [pc];rfl) (by decide +kernel) rfl
  have seven : Steps p σ code ⟨h,f4⟩ ⟨i,f4⟩ 1 :=
    step (pc:=0x401042c4) (i:=.plain (.plain (.half (.li 11 1)))) inst
      (by change s.pc+4+4+4+4+2+4 = _;rw [pc];rfl) (by decide +kernel) rfl
  have eight : Steps p σ code ⟨i,f4⟩ ⟨j,f4⟩ 1 :=
    step (pc:=0x401042c6) (i:=.plain (.plain (.full (.addi 21 27 1144)))) inst
      (by change s.pc+4+4+4+4+2+4+2 = _;rw [pc];rfl) (by decide +kernel) rfl
  have nine : Steps p σ code ⟨j,f4⟩ ⟨k,f5⟩ 1 :=
    step (pc:=0x401042ca) (i:=.select false 15 15 14) inst
      (by change s.pc+4+4+4+4+2+4+2+4 = _;rw [pc];rfl) (by decide +kernel) rfl
  have ten : Steps p σ code ⟨k,f5⟩ ⟨next k 10 (f5.reg 15),f5⟩ 1 :=
    step (pc:=0x401042ce) (i:=.move false 10 15) inst
      (by change s.pc+4+4+4+4+2+4+2+4+4 = _;rw [pc];rfl) (by decide +kernel) rfl
  have final : next k 10 (f5.reg 15) = called s := by
    unfold f5
    rw [fp_result,next,show k.pc+4 = site_1074807506.pc by
      change s.pc+4+4+4+4+2+4+2+4+4+4 = _;rw [pc];rfl]
    rfl
  have path := ((((((((one.join two).join three).join four).join five).join six).join seven).join eight).join nine).join ten
  rw [final,show f5 = output f (source s) from fp_result _ _] at path
  exact path

end GlideRV.Bridge.Glue.Flow.Clamp
