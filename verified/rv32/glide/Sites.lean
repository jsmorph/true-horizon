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
end GlideRV
