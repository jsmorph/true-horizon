import rv32.glide.Exchange
import rv32.glide.TargetGate
open P4
namespace GlideRV.Bridge.Glue
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000

variable {p : Platform} {σ : Nat → W} {code : Code} {s : State}

def scratch (first : Bool) (i : Nat) : Prop :=
  if first then i = 1424 else 912 ≤ i ∧ i ≤ 936 ∧ i%4 = 0

structure Inputs (p : Platform) (code : Code) (s : State) (f : Bool) (result : W) : Prop where
  loaded : if f then Primary.Loaded code else Alternate.Loaded code
  pc : s.pc = (gate f).post.pc - (if f then 22 else 38)
  resultPtr : if f then regs s 18 = result else regs s 24 = result + 412
  normal : ∀ i, scratch f i → Stream.Readable p (regs s 27+UInt32.ofNat i)
  apart : ∀ i, scratch f i → ∀ off : W, off.toNat < 960 → ¬result+off-(regs s 27+UInt32.ofNat i) < 4

structure Prepared (p : Platform) (σ : Nat → W) (code : Code) (s u : State)
    (f : Bool) (result : W) : Prop where
  path : Path p σ code s u
  atPC : u.pc = (gate f).post.pc
  base : u.x (owner f) = regs u 10
  member : u.x 27 + sext 12 (displacement f).val = regs u 10 + 248
  target : regs u 10 = regs s 27 + (if f then 44 else 948)
  source : regs u 11 = result+412
  except : regs u 12 = if f then 65535 else regs s 12
  incumbent : regs u 13 = regs s 13
  rival : regs u 14 = regs s 14
  since : regs u 15 = regs s 15
  now : regs u 16 = regs s 9
  panel : regs u 27 = regs s 27
  clock : regs u 9 = regs s 9
  job : regs u 18 = regs s 18
  sp : regs u 2 = regs s 2
  watched : f = false → regs u 20 = regs s 20
  outside : ∀ x : W, (∀ i, scratch f i → ¬x-(regs s 27+UInt32.ofNat i) < 4) → u.mem x = s.mem x
  retained : ∀ off : W, off.toNat < 960 → u.mem (result+off) = s.mem (result+off)

theorem prepare_image (σ : Nat → W) {f result} (h : Inputs p code s f result) :
    ∃ u, Prepared p σ code s u f result := by
  have pc := h.pc
  have win := h.loaded
  cases f with
  | true =>
    let a1 := next s 20 (regs s 27+44)
    have p0 : Path p σ code s a1 := by
      have op : (code s.pc).bind decode = some (.addi 20 27 44) := by
        change (code (s.pc)).bind decode = _
        rw [pc];exact Primary.op0 win
      apply single
      rw [one op];rfl
    let a2 := next a1 24 (regs s 18+412)
    have p1 : Path p σ code a1 a2 := by
      have op : (code a1.pc).bind decode = some (.addi 24 18 412) := by
        change (code (s.pc+4)).bind decode = _
        rw [pc];exact Primary.op1 win
      apply single
      rw [one op];rfl
    let a3 := Short.eval (.lui 12 16) a2
    have p2 : Path p σ code a2 a3 := .half (by
      change (code (s.pc+4+4)).bind short = _
      rw [pc];exact Primary.op2 win)
    let a4 := Short.eval (.mv 10 20) a3
    have p3 : Path p σ code a3 a4 := .half (by
      change (code (s.pc+4+4+2)).bind short = _
      rw [pc];exact Primary.op3 win)
    let a5 := Short.eval (.mv 11 24) a4
    have p4 : Path p σ code a4 a5 := .half (by
      change (code (s.pc+4+4+2+2)).bind short = _
      rw [pc];exact Primary.op4 win)
    let a6 := Short.eval (.addi 12 63) a5
    have p5 : Path p σ code a5 a6 := .half (by
      change (code (s.pc+4+4+2+2+2)).bind short = _
      rw [pc];exact Primary.op5 win)
    let a7 := Short.eval (.mv 16 9) a6
    have p6 : Path p σ code a6 a7 := .half (by
      change (code (s.pc+4+4+2+2+2+2)).bind short = _
      rw [pc];exact Primary.op6 win)
    let a8 := store a7 (regs s 27+UInt32.ofNat 1424) (regs s 23)
    have p7 : Path p σ code a7 a8 := by
      have op : (code a7.pc).bind decode = some (.sw 23 27 44 16) := by
        change (code (s.pc+4+4+2+2+2+2+2)).bind decode = _
        rw [pc];exact Primary.op7 win
      exact write32 op rfl rfl (h.normal 1424 (by unfold scratch;decide))
    refine ⟨a8,p0 |>.join p1 |>.join p2 |>.join p3 |>.join p4 |>.join p5 |>.join p6 |>.join p7,?_,rfl,?_,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,(by intro h;contradiction),?_,?_⟩
    · change s.pc+4+4+2+2+2+2+2+4 = _
      rw [pc];rfl
    · change regs s 27 + _ = regs s 27 + 44 + 248
      rw [UInt32.add_assoc];rfl
    · exact congrArg (· + (412:W)) (show regs s 18 = result from h.resultPtr)
    · change ((sext 6 16 <<< 12) + sext 6 63 : W) = 65535
      decide
    · intro x away
      have k1424 := away 1424 (by unfold scratch;decide)
      change (store32 s.mem (regs s 27+UInt32.ofNat 1424) (regs s 23)) x = _
      simp only [store32,ite_eq_right k1424]
    · intro off ho
      have k1424 := h.apart 1424 (by unfold scratch;decide) off ho
      change (store32 s.mem (regs s 27+UInt32.ofNat 1424) (regs s 23)) (result+off) = _
      simp only [store32,ite_eq_right k1424]
  | false =>
    let a1 := next s 21 (regs s 27+948)
    have p0 : Path p σ code s a1 := by
      have op : (code s.pc).bind decode = some (.addi 21 27 948) := by
        change (code (s.pc)).bind decode = _
        rw [pc];exact Alternate.op0 win
      apply single
      rw [one op];rfl
    let a2 := Short.eval (.mv 11 24) a1
    have p1 : Path p σ code a1 a2 := .half (by
      change (code (s.pc+4)).bind short = _
      rw [pc];exact Alternate.op1 win)
    let a3 := store a2 (regs s 27+UInt32.ofNat 912) (regs s 31)
    have p2 : Path p σ code a2 a3 := by
      have op : (code a2.pc).bind decode = some (.sw 31 27 28 16) := by
        change (code (s.pc+4+2)).bind decode = _
        rw [pc];exact Alternate.op2 win
      exact write32 op rfl rfl (h.normal 912 (by unfold scratch;decide))
    let a4 := store a3 (regs s 27+UInt32.ofNat 916) (regs s 30)
    have p3 : Path p σ code a3 a4 := by
      have op : (code a3.pc).bind decode = some (.sw 30 27 28 20) := by
        change (code (s.pc+4+2+4)).bind decode = _
        rw [pc];exact Alternate.op3 win
      exact write32 op rfl rfl (h.normal 916 (by unfold scratch;decide))
    let a5 := store a4 (regs s 27+UInt32.ofNat 920) (regs s 29)
    have p4 : Path p σ code a4 a5 := by
      have op : (code a4.pc).bind decode = some (.sw 29 27 28 24) := by
        change (code (s.pc+4+2+4+4)).bind decode = _
        rw [pc];exact Alternate.op4 win
      exact write32 op rfl rfl (h.normal 920 (by unfold scratch;decide))
    let a6 := store a5 (regs s 27+UInt32.ofNat 924) (regs s 28)
    have p5 : Path p σ code a5 a6 := by
      have op : (code a5.pc).bind decode = some (.sw 28 27 28 28) := by
        change (code (s.pc+4+2+4+4+4)).bind decode = _
        rw [pc];exact Alternate.op5 win
      exact write32 op rfl rfl (h.normal 924 (by unfold scratch;decide))
    let a7 := store a6 (regs s 27+UInt32.ofNat 928) (regs s 17)
    have p6 : Path p σ code a6 a7 := by
      have op : (code a6.pc).bind decode = some (.sw 17 27 29 0) := by
        change (code (s.pc+4+2+4+4+4+4)).bind decode = _
        rw [pc];exact Alternate.op6 win
      exact write32 op rfl rfl (h.normal 928 (by unfold scratch;decide))
    let a8 := store a7 (regs s 27+UInt32.ofNat 932) (regs s 16)
    have p7 : Path p σ code a7 a8 := by
      have op : (code a7.pc).bind decode = some (.sw 16 27 29 4) := by
        change (code (s.pc+4+2+4+4+4+4+4)).bind decode = _
        rw [pc];exact Alternate.op7 win
      exact write32 op rfl rfl (h.normal 932 (by unfold scratch;decide))
    let a9 := store a8 (regs s 27+UInt32.ofNat 936) (regs s 10)
    have p8 : Path p σ code a8 a9 := by
      have op : (code a8.pc).bind decode = some (.sw 10 27 29 8) := by
        change (code (s.pc+4+2+4+4+4+4+4+4)).bind decode = _
        rw [pc];exact Alternate.op8 win
      exact write32 op rfl rfl (h.normal 936 (by unfold scratch;decide))
    let a10 := Short.eval (.mv 16 9) a9
    have p9 : Path p σ code a9 a10 := .half (by
      change (code (s.pc+4+2+4+4+4+4+4+4+4)).bind short = _
      rw [pc];exact Alternate.op9 win)
    let a11 := Short.eval (.mv 10 21) a10
    have p10 : Path p σ code a10 a11 := .half (by
      change (code (s.pc+4+2+4+4+4+4+4+4+4+2)).bind short = _
      rw [pc];exact Alternate.op10 win)
    refine ⟨a11,p0 |>.join p1 |>.join p2 |>.join p3 |>.join p4 |>.join p5 |>.join p6 |>.join p7 |>.join p8 |>.join p9 |>.join p10,?_,rfl,?_,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,(fun _ => rfl),?_,?_⟩
    · change s.pc+4+2+4+4+4+4+4+4+4+2+2 = _
      rw [pc];rfl
    · change regs s 27 + _ = regs s 27 + 948 + 248
      rw [UInt32.add_assoc];rfl
    · exact h.resultPtr
    · intro x away
      have k936 := away 936 (by unfold scratch;decide)
      have k932 := away 932 (by unfold scratch;decide)
      have k928 := away 928 (by unfold scratch;decide)
      have k924 := away 924 (by unfold scratch;decide)
      have k920 := away 920 (by unfold scratch;decide)
      have k916 := away 916 (by unfold scratch;decide)
      have k912 := away 912 (by unfold scratch;decide)
      change (store32 (store32 (store32 (store32 (store32 (store32 (store32 s.mem (regs s 27+UInt32.ofNat 912) (regs s 31)) (regs s 27+UInt32.ofNat 916) (regs s 30)) (regs s 27+UInt32.ofNat 920) (regs s 29)) (regs s 27+UInt32.ofNat 924) (regs s 28)) (regs s 27+UInt32.ofNat 928) (regs s 17)) (regs s 27+UInt32.ofNat 932) (regs s 16)) (regs s 27+UInt32.ofNat 936) (regs s 10)) x = _
      simp only [store32,ite_eq_right k912,ite_eq_right k916,ite_eq_right k920,ite_eq_right k924,ite_eq_right k928,ite_eq_right k932,ite_eq_right k936]
    · intro off ho
      have k936 := h.apart 936 (by unfold scratch;decide) off ho
      have k932 := h.apart 932 (by unfold scratch;decide) off ho
      have k928 := h.apart 928 (by unfold scratch;decide) off ho
      have k924 := h.apart 924 (by unfold scratch;decide) off ho
      have k920 := h.apart 920 (by unfold scratch;decide) off ho
      have k916 := h.apart 916 (by unfold scratch;decide) off ho
      have k912 := h.apart 912 (by unfold scratch;decide) off ho
      change (store32 (store32 (store32 (store32 (store32 (store32 (store32 s.mem (regs s 27+UInt32.ofNat 912) (regs s 31)) (regs s 27+UInt32.ofNat 916) (regs s 30)) (regs s 27+UInt32.ofNat 920) (regs s 29)) (regs s 27+UInt32.ofNat 924) (regs s 28)) (regs s 27+UInt32.ofNat 928) (regs s 17)) (regs s 27+UInt32.ofNat 932) (regs s 16)) (regs s 27+UInt32.ofNat 936) (regs s 10)) (result+off) = _
      simp only [store32,ite_eq_right k912,ite_eq_right k916,ite_eq_right k920,ite_eq_right k924,ite_eq_right k928,ite_eq_right k932,ite_eq_right k936]

theorem watch_args (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (win : WatchArgs.Loaded code) (pc : s.pc = forward.watch.pc-6) :
    ∃ u, Path p σ code s u ∧ u.pc = forward.watch.pc ∧ u.mem = s.mem ∧
      regs u 10 = regs s 21 ∧ regs u 21 = regs u 10 ∧ regs u 11 = regs s 20 ∧ regs u 12 = regs s 11 := by
  let a := Short.eval (.mv 12 11) s
  have seconds : Path p σ code s a := .half (by rw [pc];exact WatchArgs.op0 win)
  let b := Short.eval (.mv 10 21) a
  have output : Path p σ code a b := .half (by
    change (code (s.pc+2)).bind short = _
    rw [pc];exact WatchArgs.op1 win)
  let v := Short.eval (.mv 11 20) b
  have input : Path p σ code b v := .half (by
    change (code (s.pc+2+2)).bind short = _
    rw [pc];exact WatchArgs.op2 win)
  refine ⟨v,seconds.join output |>.join input,?_,rfl,rfl,rfl,rfl,rfl⟩
  change s.pc+2+2+2 = _
  rw [pc];rfl
end GlideRV.Bridge.Glue
