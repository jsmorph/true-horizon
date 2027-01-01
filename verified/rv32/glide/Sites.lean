import rv32.glide.LoopFile
open P4
namespace GlideRV
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

structure Site where
  pc : W
  target : W
  app : List UInt8
  elf : List UInt8
  w : Fin 2
  x : Fin 1024
  y : Fin 2
  z : Fin 256

def link (pc : W) := pc+4
def entered (a : Site) (s : State) := {s.setX 1 (link a.pc) with pc := a.target}

def Site.good (a : Site) : Bool :=
  a.pc%2 == 0 && a.target%4 == 0 && link a.pc%2 == 0 &&
  (link a.pc &&& 0xfffffffe) == link a.pc && a.app == a.elf && a.app.length == 4 &&
  decide ((Dwell.unpack a.app).head?.bind decode = some (.jal 1 a.w a.x a.y a.z)) &&
  a.pc+jOffset a.w a.x a.y a.z == a.target

theorem transfer {a : Site} (h : a.good = true) (p : Platform) (σ : Nat → W)
    (code : Code) (s : State) (pc : s.pc = a.pc) (atPC : code a.pc = (Dwell.unpack a.app).head?) :
    step p σ code s = some (entered a s) ∧ Address (entered a s) ∧
    (entered a s).x 1 = a.pc+4 ∧ (entered a s).mem = s.mem ∧
    (entered a s).trace = s.trace ∧ (entered a s).reads = s.reads ∧
    ∀ i : Fin 32, i ≠ 1 → (entered a s).x i = s.x i := by
  simp only [Site.good,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_,target⟩,even⟩,mask⟩,_⟩,_⟩,hd⟩,d⟩ := h
  have half : a.target%2 = 0 := by
    simp only [← UInt32.toNat_inj,UInt32.toNat_mod,UInt32.reduceToNat] at target ⊢
    omega
  refine ⟨?_,⟨mask,even⟩,rfl,rfl,rfl,rfl,?_⟩
  · have found : (code s.pc).bind decode = some (.jal 1 a.w a.x a.y a.z) := by
      rw [pc,atPC]; exact of_decide_eq_true hd
    rw [one found]
    simp only [exec,jump,pc,d,half,↓reduceIte,entered,link]
  · intro i ne
    have eq : i.val ≠ 1 := fun h => ne (Fin.ext h)
    simp only [entered,State.setX,State.x]
    split
    · rfl
    · simp;intro;exfalso;omega

theorem return_image {a bytes ops rule} (site : Site.good a = true)
    (v : Verified a.target bytes ops rule) (p : Platform) (σ : Nat → W)
    (code : Code) (s : State) (pc : s.pc = a.pc) (atPC : code a.pc = (Dwell.unpack a.app).head?)
    (incl : Includes (fetch a.target bytes) code) :
    ∃ t, run p σ code (ops.length+2) s = some t ∧ t.pc = a.pc+4 ∧ Same (entered a s) t ∧
      rule (regs (entered a s)) (regs t 10,regs t 11) := by
  obtain ⟨jump,addr,ra,_⟩ := transfer site p σ code s pc atPC
  obtain ⟨t,ran,ret,rest⟩ := v.2 p σ code (entered a s) incl rfl addr
  exact ⟨t,by rw [run,jump];exact ran,ret.trans ra,rest⟩

theorem loop_return_image {a bytes loop rule} (site : Site.good a = true)
    (v : Stream.Checked a.target bytes loop rule) (p : Platform) (σ : Nat → W)
    (code : Code) (s : State) (pc : s.pc = a.pc) (atPC : code a.pc = (Dwell.unpack a.app).head?)
    (incl : Includes (fetch a.target bytes) code) (xs : List W)
    (count : (regs s 16).toNat = xs.length) (arr : Stream.ArrayAt p s.mem (regs s 17) xs) :
    ∃ t, run p σ code (Stream.steps loop xs.length+1) s = some t ∧ t.pc = a.pc+4 ∧
      Same (entered a s) t ∧ rule (regs (entered a s)) xs (regs t 10,regs t 11) := by
  obtain ⟨jump,addr,ra,_⟩ := transfer site p σ code s pc atPC
  obtain ⟨t,ran,ret,rest⟩ := v.2 p σ code (entered a s) xs incl rfl addr count arr
  exact ⟨t,by rw [run,jump];exact ran,ret.trans ra,rest⟩

-- Long direct calls introduced by the linker when JAL is out of range.
structure LongSite where
  pc : W
  target : W
  app : List UInt8
  elf : List UInt8
  high : Fin 1048576
  low : Fin 4096

def LongSite.base (a : LongSite) := a.pc + UInt32.ofNat (a.high.val * 4096)
def LongSite.good (a : LongSite) : Bool :=
  a.pc%2 == 0 && a.target%2 == 0 && (a.pc+8)%2 == 0 &&
  ((a.pc+8) &&& 0xfffffffe) == a.pc+8 && a.app == a.elf && a.app.length == 8 &&
  decide ((Dwell.unpack a.app).head?.bind decode = some (.auipc 1 a.high)) &&
  decide ((Dwell.unpack a.app)[1]?.bind decode = some (.jalr 1 1 a.low)) &&
  ((a.base + sext 12 a.low.val) &&& 0xfffffffe) == a.target

def LongSite.middle (a : LongSite) (s : State) := {s.setX 1 a.base with pc := a.pc+4}
def LongSite.enter (a : LongSite) (s : State) := {(a.middle s).setX 1 (a.pc+8) with pc := a.target}

theorem longTransfer {a : LongSite} (h : a.good = true) (p : Platform) (σ : Nat → W)
    (code : Code) (s : State) (pc : s.pc = a.pc)
    (upper : code a.pc = (Dwell.unpack a.app).head?)
    (lower : code (a.pc+4) = (Dwell.unpack a.app)[1]?) :
    run p σ code 2 s = some (a.enter s) ∧ Address (a.enter s) ∧
    (a.enter s).x 1 = a.pc+8 ∧ (a.enter s).mem = s.mem ∧
    (a.enter s).trace = s.trace ∧ (a.enter s).reads = s.reads ∧
    ∀ i : Fin 32, i ≠ 1 → (a.enter s).x i = s.x i := by
  simp only [LongSite.good,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,target⟩,even⟩,mask⟩,_⟩,_⟩,up⟩,lo⟩,dst⟩ := h
  have u : (code s.pc).bind decode = some (.auipc 1 a.high) := by
    rw [pc,upper];exact of_decide_eq_true up
  have l : (code (a.middle s).pc).bind decode = some (.jalr 1 1 a.low) := by
    change (code (a.pc+4)).bind decode = _
    rw [lower];exact of_decide_eq_true lo
  have first : step p σ code s = some (a.middle s) := by
    rw [one u]
    simp only [exec,pc,LongSite.middle,LongSite.base]
  have second : step p σ code (a.middle s) = some (a.enter s) := by
    rw [one l]
    have plus : (a.middle s).pc+4 = a.pc+8 := UInt32.add_assoc a.pc 4 4
    simp only [exec,show (a.middle s).x 1 = a.base from rfl,plus,dst,jump,target,
      ↓reduceIte,LongSite.enter]
  refine ⟨by rw [run,first,Option.bind_some,run,second];rfl,⟨mask,even⟩,rfl,rfl,rfl,rfl,?_⟩
  intro i ne
  have eq : i.val ≠ 1 := fun h => ne (Fin.ext h)
  simp only [LongSite.enter,LongSite.middle,State.setX,State.x]
  split
  · rfl
  · simp [show i.val - 1 ≠ 0 by omega]

end GlideRV
