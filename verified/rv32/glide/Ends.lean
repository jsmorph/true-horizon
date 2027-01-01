import rv32.glide.Packet
open P4
namespace GlideRV.Bridge.Fill
set_option maxHeartbeats 4700000
set_option maxRecDepth 4800

variable {p : Platform} {σ : Nat → W} {code : Code} {s : State}

structure Saved (s : State) (m : Regs) : Prop where
  x1 : m 84 = regs s 1
  x8 : m 85 = regs s 8
  x9 : m 86 = regs s 9
  x18 : m 87 = regs s 18
  x19 : m 88 = regs s 19
  x20 : m 89 = regs s 20
  x21 : m 90 = regs s 21
  x22 : m 91 = regs s 22
  x23 : m 92 = regs s 23
  x24 : m 93 = regs s 24
  x25 : m 94 = regs s 25
  x26 : m 95 = regs s 26
  x27 : m 96 = regs s 27
theorem Saved.preserve {m w : Regs} (h : Saved s m) (a : ∀ j, 84 ≤ j → w j = m j) : Saved s w := by
  constructor
  · exact (a 84 (by decide)).trans h.x1
  · exact (a 85 (by decide)).trans h.x8
  · exact (a 86 (by decide)).trans h.x9
  · exact (a 87 (by decide)).trans h.x18
  · exact (a 88 (by decide)).trans h.x19
  · exact (a 89 (by decide)).trans h.x20
  · exact (a 90 (by decide)).trans h.x21
  · exact (a 91 (by decide)).trans h.x22
  · exact (a 92 (by decide)).trans h.x23
  · exact (a 93 (by decide)).trans h.x24
  · exact (a 94 (by decide)).trans h.x25
  · exact (a 95 (by decide)).trans h.x26
  · exact (a 96 (by decide)).trans h.x27

structure Seed (s : State) (n : W) (m : Regs) : Prop where
  size : m 0 = count n
  since : m 3 = regs s 15
  time : m 4 = regs s 16
  raw : m 5 = 0
  id : m 18 = 65535
  score : m 36 = 0

local macro "safe" : term => `(by exact of_decide_eq_true rfl)

theorem setup (inc : Installed code) (entry : s.pc = pc)
    (l : Layout (context p σ code s)) (n : W)
    (src : Source (context p σ code s) (regs s 11+0) n) :
    let c := context p σ code s
    ∃ m, At c (pc+136) 34 (live c (count n) 0 0 0) m ∧ Saved s m ∧ Seed s n m ∧
      ∀ j, 49 ≤ j → j < 62 → m j = c.input j := by
  let c := context p σ code s
  have q0 := start (c := c) entry
  have q1 := q0.alu .addi 2 2 0 4016 (regs s 2) 0 (d0 inc) (by decide) rfl rfl
  have q2 := q1.write l 2 1 24 84 (stack s) (regs s 1) (d1 inc) safe rfl rfl (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q3 := q2.write l 2 8 28 85 (stack s) (regs s 8) (d2 inc) safe rfl rfl (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q4 := q3.write l 2 9 32 86 (stack s) (regs s 9) (d3 inc) safe rfl rfl (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q5 := q4.write l 2 18 36 87 (stack s) (regs s 18) (d4 inc) safe rfl rfl (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q6 := q5.write l 2 19 40 88 (stack s) (regs s 19) (d5 inc) safe rfl rfl (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q7 := q6.write l 2 20 44 89 (stack s) (regs s 20) (d6 inc) safe rfl rfl (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q8 := q7.write l 2 21 48 90 (stack s) (regs s 21) (d7 inc) safe rfl rfl (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q9 := q8.write l 2 22 52 91 (stack s) (regs s 22) (d8 inc) safe rfl rfl (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q10 := q9.write l 2 23 56 92 (stack s) (regs s 23) (d9 inc) safe rfl rfl (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q11 := q10.write l 2 24 60 93 (stack s) (regs s 24) (d10 inc) safe rfl rfl (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q12 := q11.write l 2 25 64 94 (stack s) (regs s 25) (d11 inc) safe rfl rfl (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q13 := q12.write l 2 26 68 95 (stack s) (regs s 26) (d12 inc) safe rfl rfl (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q14 := q13.write l 2 27 72 96 (stack s) (regs s 27) (d13 inc) safe rfl rfl (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q15 := q14.alu .addi 8 10 0 0 (regs s 10) 0 (d14 inc) (by decide) rfl rfl
  have q16 := q15.alu .addi 9 10 0 0 (regs s 10) 0 (d15 inc) (by decide) rfl rfl
  have q17 := q16.alu .addi 18 11 0 0 (regs s 11) 0 (d16 inc) (by decide) rfl rfl
  have q18 := q17.alu .addi 19 12 0 0 (regs s 12) 0 (d17 inc) (by decide) rfl rfl
  have q19 := q18.alu .addi 20 13 0 0 (regs s 13) 0 (d18 inc) (by decide) rfl rfl
  have q20 := q19.alu .addi 21 14 0 0 (regs s 14) 0 (d19 inc) (by decide) rfl rfl
  have q21 := q20.source 22 18 0 (regs s 11) n (d20 inc) (by decide) rfl src
  have q22 := q21.alu .sltiu 5 22 0 13 n 0 (d21 inc) (by decide) rfl rfl
  have q23 := q22.alu .mul 22 22 5 0 n (bit n 13) (d22 inc) (by decide) rfl rfl
  have q24 := q23.alu .addi 23 0 0 0 0 0 (d23 inc) (by decide) rfl rfl
  have q25 := q24.alu .addi 26 0 0 0 0 0 (d24 inc) (by decide) rfl rfl
  have q26 := q25.alu .addi 27 0 0 0 0 0 (d25 inc) (by decide) rfl rfl
  have q27 := q26.write l 8 22 0 0 (regs s 10) (count n) (d26 inc) safe rfl rfl rfl
  have q28 := q27.write l 8 15 12 3 (regs s 10) (regs s 15) (d27 inc) safe rfl rfl rfl
  have q29 := q28.write l 8 16 16 4 (regs s 10) (regs s 16) (d28 inc) safe rfl rfl rfl
  have q30 := q29.write l 8 0 20 5 (regs s 10) 0 (d29 inc) safe rfl rfl rfl
  have q31 := q30.alu .lui 5 0 0 16 0 0 (d30 inc) (by decide) rfl rfl
  have q32 := q31.alu .addi 5 5 0 4095 65536 0 (d31 inc) (by decide) rfl rfl
  have q33 := q32.write l 8 5 72 18 (regs s 10) 65535 (d32 inc) safe rfl rfl rfl
  have q34 := q33.write l 8 0 144 36 (regs s 10) 0 (d33 inc) safe rfl rfl rfl
  refine ⟨_,head q34 ?_,?_,?_,?_⟩
  · unfold Values
    exact ⟨rfl,rfl,rfl,rfl,rfl,by simp only [dest,show UInt32.ofNat 0 = 0 from rfl,Nat.mul_zero,UInt32.add_zero];rfl,
      by simp only [cursor,show UInt32.ofNat 0 = 0 from rfl,Nat.mul_zero,UInt32.add_zero];rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · constructor <;> rfl
  · constructor <;> rfl
  · intro j lo hi
    simp only [save]
    repeat' first | rfl | rw [ite_eq_right (by omega)]

def donePacket (m : Regs) (mine rival : W) := save (save m 1 mine) 2 rival

theorem finish {m : Regs} {i k : Nat} {n mine rival : W}
    (inc : Installed code) (ra : Address s) (l : Layout (context p σ code s))
    (frame : Saved s m) (eq : UInt32.ofNat i = n)
    (h : At (context p σ code s) (pc+136) k (live (context p σ code s) n i mine rival) m) :
    let c := context p σ code s
    ∃ t, run p σ code (k+18) s = some t ∧ t.pc = s.x 1 ∧
      Memory c (donePacket m mine rival) t ∧
      ∀ j, j < 32 → caller j = false → regs t j = regs s j := by
  let c := context p σ code s
  have q90 := h.branch 23 22 (UInt32.ofNat i) n (pc+360) (d34 inc) (by decide) rfl rfl
    (by rw [ite_eq_left eq];rfl)
  have q91 := q90.write l 8 26 4 1 (regs s 10) mine (d90 inc) safe rfl rfl rfl
  have q92 := q91.write l 8 27 8 2 (regs s 10) rival (d91 inc) safe rfl rfl rfl
  have q93 := q92.read l 1 2 24 84 (stack s) (d92 inc) safe rfl
    (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q94 := q93.read l 8 2 28 85 (stack s) (d93 inc) safe rfl
    (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q95 := q94.read l 9 2 32 86 (stack s) (d94 inc) safe rfl
    (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q96 := q95.read l 18 2 36 87 (stack s) (d95 inc) safe rfl
    (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q97 := q96.read l 19 2 40 88 (stack s) (d96 inc) safe rfl
    (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q98 := q97.read l 20 2 44 89 (stack s) (d97 inc) safe rfl
    (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q99 := q98.read l 21 2 48 90 (stack s) (d98 inc) safe rfl
    (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q100 := q99.read l 22 2 52 91 (stack s) (d99 inc) safe rfl
    (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q101 := q100.read l 23 2 56 92 (stack s) (d100 inc) safe rfl
    (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q102 := q101.read l 24 2 60 93 (stack s) (d101 inc) safe rfl
    (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q103 := q102.read l 25 2 64 94 (stack s) (d102 inc) safe rfl
    (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q104 := q103.read l 26 2 68 95 (stack s) (d103 inc) safe rfl
    (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q105 := q104.read l 27 2 72 96 (stack s) (d104 inc) safe rfl
    (by simp [stack,Context.slot,UInt32.add_assoc];rfl)
  have q106 := q105.alu .addi 2 2 0 80 (stack s) 0 (d105 inc) (by decide) rfl rfl
  obtain ⟨t,run,pc,f,z⟩ := q106.finish ra (d106 inc) (congrArg some frame.x1)
  refine ⟨t,run,pc,z,?_⟩
  intro j hj ok
  apply f j hj
  have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 8 ∨ j = 9 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 := by simp [caller] at ok;omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact congrArg some frame.x1
  · change some (stack s + 80) = _
    rw [stack,UInt32.add_assoc,show (4294967216 : W)+80 = 0 from rfl,UInt32.add_zero]
  · rfl
  · rfl
  · exact congrArg some frame.x8
  · exact congrArg some frame.x9
  · exact congrArg some frame.x18
  · exact congrArg some frame.x19
  · exact congrArg some frame.x20
  · exact congrArg some frame.x21
  · exact congrArg some frame.x22
  · exact congrArg some frame.x23
  · exact congrArg some frame.x24
  · exact congrArg some frame.x25
  · exact congrArg some frame.x26
  · exact congrArg some frame.x27
end GlideRV.Bridge.Fill
