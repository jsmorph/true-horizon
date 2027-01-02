import rv32.glide.PacketTailMachine
open P4
namespace GlideRV.Bridge.Glue.Flow.PacketTail
set_option maxHeartbeats 8000000
set_option maxRecDepth 35000

def offsets : List W := [16,20,24,28,32,12,36,40]
def Mapped (p : Platform) (m : M) :=
  ∀ k, k ∈ offsets → Span.normal p (m.cpu.x 8+k) 4 = true

def Shape (p : Platform) : W → W → List (W × Op) → Prop
  | _,_,[] => True
  | base,pc,(a,op)::xs => pc = a ∧
    match op with
    | .minimum _ _ _ => Shape p base (pc+4) xs
    | .lessEqual d _ _ => d ≠ 8 ∧ Shape p base (pc+4) xs
    | .floatStore _ r k bytes => r = 8 ∧ Span.normal p (base+k) 4 = true ∧ Shape p base (pc+bytes) xs
    | .store _ r k => r = 8 ∧ Span.normal p (base+k) 4 = true ∧ Shape p base (pc+2) xs
    | .move d _ => d ≠ 8 ∧ Shape p base (pc+2) xs
    | .jal _ => xs = []

theorem ready_shape (p : Platform) (m : M) (xs : List (W × Op))
    (h : Shape p (m.cpu.x 8) m.cpu.pc xs) : Ready p m xs := by
  induction xs generalizing m with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨pc,op⟩ := a
    obtain ⟨loc,rest⟩ := h
    cases op with
    | minimum d a b => exact ⟨loc,rfl,ih (execute m (.minimum d a b)) rest⟩
    | lessEqual d a b =>
      obtain ⟨ne,next⟩ := rest
      refine ⟨loc,rfl,ih (execute m (.lessEqual d a b)) ?_⟩
      change Shape p ((m.cpu.setX d (leWord (m.fp.reg a) (m.fp.reg b))).x 8) (m.cpu.pc+4) xs
      rw [Span.write _ _ _ _ (Ne.symm ne)]
      exact next
    | floatStore v a k bytes =>
      obtain ⟨eq,map,next⟩ := rest
      subst a
      exact ⟨loc,map,ih (execute m (.floatStore v 8 k bytes)) next⟩
    | store v a k =>
      obtain ⟨eq,map,next⟩ := rest
      subst a
      exact ⟨loc,map,ih (execute m (.store v 8 k)) next⟩
    | move d a =>
      obtain ⟨ne,next⟩ := rest
      refine ⟨loc,rfl,ih (execute m (.move d a)) ?_⟩
      change Shape p ((m.cpu.setX d (m.cpu.x a)).x 8) (m.cpu.pc+2) xs
      rw [Span.write _ _ _ _ (Ne.symm ne)]
      exact next
    | jal target =>
      change xs = [] at rest
      subst xs
      exact ⟨loc,rfl,True.intro⟩

theorem ready (p : Platform) (m : M) (pc : m.cpu.pc = entry) (ok : Mapped p m) :
    Ready p m schedule := by
  apply ready_shape
  rw [pc]
  simp only [schedule,Shape]
  repeat' apply And.intro
  all_goals first | exact True.intro | (apply ok;decide +kernel) | decide +kernel

-- Packet write order comes from the compiled stores. The specification
-- gives each value in terms of the actual incoming floating registers,
-- separately from their stepwise mutation.
def writes (m : M) : List (Nat × W) :=
  [(4,m.fp.reg 8),(5,m.fp.reg 20),(6,m.fp.reg 18),(7,m.fp.reg 22),(8,m.fp.reg 19),
   (3,m.fp.reg 10),(9,Clamp.pick true (m.fp.reg 21) (m.fp.reg 8)),
   (10,leWord (m.fp.reg 8) (m.fp.reg 21))]

def written (base : W) (mem : Bytes) : List (Nat × W) → Bytes
  | [] => mem
  | (i,v)::xs => written base (store32 mem (base+UInt32.ofNat (4*i)) v) xs

def packetMemory (m : M) := written (m.cpu.x 8) m.cpu.mem (writes m)

structure Entered (m t : M) : Prop where
  pc : t.cpu.pc = Aircraft.address
  ra : t.cpu.x 1 = PathReturn.accepted
  sp : t.cpu.x 2 = m.cpu.x 2
  base : t.cpu.x 8 = m.cpu.x 8
  arg : t.cpu.x 10 = m.cpu.x 8
  mem : t.cpu.mem = packetMemory m

theorem packet_memory (m : M) : (follow m schedule).cpu.mem = packetMemory m := by
  simp only [follow,schedule,execute,minimum,lessEqual,save,WorkerTime.arithmetic,
    WorkerTime.set,Span.enter,Clamp.put,Fin.reduceEq,↓reduceIte,packetMemory,writes,written]
  rfl

theorem entered (m : M) (pc : m.cpu.pc = entry) : Entered m (follow m schedule) := by
  refine ⟨rfl,?_,rfl,rfl,rfl,packet_memory m⟩
  change m.cpu.pc+4+4+2+4+4+4+4+2+2+2+2+4 = _
  rw [pc]
  decide +kernel

theorem complete {p : Platform} {code : Code} {m : M} (inst : Installed code)
    (pc : m.cpu.pc = entry) (ok : Mapped p m) :
    ∃ t, run p code 12 m = some t ∧ Entered m t := by
  exact ⟨follow m schedule,trace inst m schedule (fun _ h => h) (ready p m pc ok),entered m pc⟩

end GlideRV.Bridge.Glue.Flow.PacketTail
