import rv32.glide.GeoImage
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

-- The same five nonvolatile registers must reach the watch setup.
structure Fixed (s t : State) : Prop where
  sp : regs t 2 = regs s 2
  clock : regs t 9 = regs s 9
  data : regs t 18 = regs s 18
  count : regs t 24 = regs s 24
  pane : regs t 27 = regs s 27

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}
    {pc : W}

theorem Fixed.join (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  ⟨b.sp.trans a.sp,b.clock.trans a.clock,b.data.trans a.data,
    b.count.trans a.count,b.pane.trans a.pane⟩

theorem lw {d a : Fin 32} {k : Fin 4096} {loc : W}
    (loaded : Loaded code) (atPC' : s.pc = pc)
    (op : (pc,I.full (.lw d a k)) ∈ schedule)
    (addr : s.x a + sext 12 k.val = loc) (read : Stream.Readable p loc) :
    Steps p σ code lib s (next s d (load32 s.mem loc)) 1 := by
  apply atPC loaded atPC' op
  simp [executeI,exec,loadWord,addr,read.1,read.2.1,read.2.2,next]

theorem swsp {d : Fin 32} {k : W}
    (loaded : Loaded code) (atPC' : s.pc = pc)
    (op : (pc,I.save d k) ∈ schedule) (read : Stream.Readable p (s.x 2+k)) :
    Steps p σ code lib s (saveAt s d k) 1 := by
  apply atPC loaded atPC' op
  simp [executeI,storeWord,read.1,read.2.1,read.2.2,saveAt]

def halfReg (s : State) (d : Fin 32) (v : W) := {s.setX d v with pc := s.pc+2}

theorem lwsp {d : Fin 32} {k v : W}
    (loaded : Loaded code) (atPC' : s.pc = pc)
    (op : (pc,I.stack d k) ∈ schedule) (read : Stream.Readable p (s.x 2+k))
    (word : load32 s.mem (s.x 2+k) = v) :
    Steps p σ code lib s (halfReg s d v) 1 := by
  apply atPC loaded atPC' op
  simp [executeI,loadWord,read.1,read.2.1,read.2.2,halfReg,word]

def linkState (s : State) (addr : W) := {s.setX 1 (s.pc+8) with pc := addr}

theorem long_call {hi : Fin 1048576} {lo : Fin 4096} {target : W}
    (loaded : Loaded code) (start : s.pc = pc)
    (upper : (pc,I.full (.auipc 1 hi)) ∈ schedule)
    (lower : (pc+4,I.full (.jalr 1 1 lo)) ∈ schedule)
    (dest : ((pc+UInt32.ofNat (hi.val*4096)+sext 12 lo.val) &&& 0xfffffffe) = target)
    (aligned : target%2 = 0) :
    ∃ u, Steps p σ code lib s u 2 ∧ u.pc = target ∧ u.x 1 = pc+8 ∧
      Fixed s u ∧ u.mem = s.mem ∧ fromRegs u 10 = fromRegs s 10 ∧
      fromRegs u 12 = fromRegs s 12 ∧ regs u 25 = regs s 25 ∧
      regs u 20 = regs s 20 ∧ regs u 21 = regs s 21 := by
  let a := next s 1 (s.pc+UInt32.ofNat (hi.val*4096))
  let b := {a.setX 1 (a.pc+4) with pc := target}
  have one : Steps p σ code lib s a 1 := atPC loaded start upper rfl
  have pos : a.pc = pc+4 := congrArg (·+4) start
  have addr : (a.x 1 + sext 12 lo.val) &&& 0xfffffffe = target := by
    change (s.pc+UInt32.ofNat (hi.val*4096)+sext 12 lo.val) &&& 0xfffffffe = _
    rw [start,dest]
  have two : Steps p σ code lib a b 1 := by
    apply atPC loaded pos lower
    simp only [executeI,exec,addr,jump,aligned,↓reduceIte];rfl
  refine ⟨b,one.join two,rfl,?_,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change a.pc+4 = _
  rw [pos,UInt32.add_assoc];rfl

theorem sub_return (h : s.pc = subAddress) :
    Steps p σ code lib s (difference lib s) 1 := by
  rw [Steps,runN,tick,ite_eq_left h];rfl

theorem less_return (h : s.pc = lessAddress) :
    Steps p σ code lib s (compareReturn lib s) 1 := by
  rw [Steps,runN,tick,h,ite_eq_right (show lessAddress ≠ subAddress by decide),ite_eq_left rfl];rfl

-- Two C.SWSP stores and the matching C.LWSP reloads. No assumption on
-- old stack contents. The low word must survive the second store.
def spill (m : Bytes) (sp k : W) (v : Pair) :=
  store32 (store32 m (sp+k) v.lo) (sp+(k+4)) v.hi

theorem spilled (m : Bytes) (sp k : W) (v : Pair) :
    load32 (spill m sp k v) (sp+k) = v.lo ∧ load32 (spill m sp k v) (sp+(k+4)) = v.hi := by
  refine ⟨?_,Dwell.load_same _ _ _⟩
  have stable (i : W) (hi : i.toNat < 4) :
      spill m sp k v (sp+k+i) = store32 m (sp+k) v.lo (sp+k+i) := by
    unfold spill
    rw [store32,ite_eq_right]
    rw [←UInt32.add_assoc sp k 4,delta,UInt32.lt_iff_toNat_lt,UInt32.toNat_sub]
    simp only [UInt32.reduceToNat]
    omega
  have first : spill m sp k v (sp+k) = store32 m (sp+k) v.lo (sp+k) := by
    simpa using stable 0 (by decide)
  rw [load32,first,stable 1 (by decide),stable 2 (by decide),stable 3 (by decide)]
  exact Dwell.load_same _ _ _

end GlideRV.Bridge.Glue.Flow.Geo
