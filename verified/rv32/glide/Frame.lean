import rv32.glide.Stack
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000

-- The four words consumed by the two linked epilogues. The only
-- external frame obligation is on the call to floating-point ROM.
def savedByte (k : W) := 152 ≤ k.toNat ∧ k.toNat < 160 ∨ 360 ≤ k.toNat ∧ k.toNat < 368
def RomFrame (sp : W) (m rom : Bytes) :=
  ∀ k, savedByte k → rom (sp+k) = m (sp+k)

variable {p : Platform} {σ : Nat → W} {code : Code} {j : Trip p σ code}
    {u : State} {rom m : Bytes} {dest : W} {f : Bool}

theorem field_apart (arg : regs j.terrain 10 = regs j.terrain 2 + 76)
    (k : W) (live : savedByte k) (i : Nat) (hi : i < j.field.size) :
    ¬regs j.terrain 2+k-j.field.slot i < 4 := by
  change i < 13 at hi
  unfold savedByte at live
  by_cases h : i < 9
  · simp only [Trip.field,Field.context,Context.slot,h,ite_true,arg,UInt32.add_assoc,delta]
    simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat,
      UInt32.toNat_ofNat']
    omega
  · simp only [Trip.field,Field.context,Context.slot,h,ite_false,UInt32.add_assoc,delta]
    change ¬k-(4294967280+UInt32.ofNat (4*(i-9))) < 4
    simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat,
      UInt32.toNat_ofNat']
    omega

theorem score_apart (sp k : W) (live : savedByte k) (f : Bool) :
    ¬sp+k-(row sp f+12+12) < 4 := by
  unfold savedByte at live
  cases f <;> simp only [row,Bool.false_eq_true,↓reduceIte,UInt32.add_assoc,delta,
    UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat] <;> omega

theorem field_frame (arg : regs j.terrain 10 = regs j.terrain 2 + 76)
    (ptr : regs j.terrain 9 = row (regs j.terrain 2) f+12)
    (pc : j.terrain.x 1 = Score.startPC)
    (prior : Saved (regs j.terrain 2) f dest j.terrain.mem)
    (ran : run p σ code (Field.steps j.heights.length) j.terrain = some u)
    (write : Score.project u rom = some (0x40104bce,m))
    (external : load32 u.mem (regs u 2+104) ≠ 0 → RomFrame (regs j.terrain 2) u.mem rom) :
    Saved (regs j.terrain 2) f dest m := by
  obtain ⟨_,derived⟩ := trip_image j
  obtain ⟨_,v,ret,_,_⟩ := derived.field
  have eq : run p σ code (Field.steps j.heights.length) j.terrain = some v := ret.ran
  rw [ran] at eq
  cases Option.some.inj eq
  have effect := Score.store_image u (ret.pc.trans pc) rom
  dsimp only at effect
  rw [effect] at write
  have changeMem := (Prod.mk.inj (Option.some.inj write)).2.symm
  have address : regs u 9 = row (regs j.terrain 2) f+12 :=
    (ret.preserved 9 (by decide) (by decide)).trans ptr
  let sp := regs j.terrain 2
  have byte (k : W) (hk : savedByte k) : m (sp+k) = j.terrain.mem (sp+k) := by
    rw [changeMem,address,store32,ite_eq_right (score_apart sp k hk f)]
    have before : u.mem (sp+k) = j.terrain.mem (sp+k) := ret.outside _ (field_apart arg k hk)
    split
    · exact before
    · rename_i called
      exact (external called k hk).trans before
  have word (k : W) (hk : k = 156 ∨ k = 152 ∨ k = 364 ∨ k = 360) :
      load32 m (sp+k) = load32 j.terrain.mem (sp+k) := by
    rw [load32,load32]
    simp only [UInt32.add_assoc]
    rw [byte k (by rcases hk with rfl|rfl|rfl|rfl <;> unfold savedByte <;> decide),
        byte (k+1) (by rcases hk with rfl|rfl|rfl|rfl <;> unfold savedByte <;> decide),
        byte (k+2) (by rcases hk with rfl|rfl|rfl|rfl <;> unfold savedByte <;> decide),
        byte (k+3) (by rcases hk with rfl|rfl|rfl|rfl <;> unfold savedByte <;> decide)]
  exact ⟨(word 156 (by decide)).trans prior.spare,(word 152 (by decide)).trans prior.field,
    (word 364 (by decide)).trans prior.judge,(word 360 (by decide)).trans prior.result⟩
end GlideRV.Bridge.Glue.Flow
