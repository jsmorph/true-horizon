import rv32.glide.Timer
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

-- The identifiers are little-endian unsigned halfwords. No narrowing
-- of a selected ID is silently assumed.
theorem patch_half (m : Bytes) (a x : W) : half (patch m a x 2) a = x &&& 65535 := by
  have t : a+1-a = 1 := by rw [UInt32.add_comm,UInt32.add_sub_cancel]
  simp only [half,patch,UInt32.sub_self,t]
  change (x.toUInt8.toUInt32 ||| (x >>> (8 : W)).toUInt8.toUInt32 <<< (8 : W)) = _
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have cut (x : BitVec 32) {k : Nat} (hk : k < 32) :
      (x % 256#32)[k] = (decide (k < 8) && x[k]) := Nat.testBit_mod_two_pow x.toNat 8 k
  have mask : (65535#32)[i] = decide (i < 16) := Nat.testBit_two_pow_sub_one 16 i
  simp
  simp only [cut,BitVec.getElem_ushiftRight,mask]
  by_cases a : i < 8
  · simp [a,show i < 16 by omega]
  by_cases b : i < 16
  · simp [a,b,show i - 8 < 8 by omega,show 8+(i-8) = i by omega,BitVec.getLsbD_eq_getElem hi]
  simp [a,b,show ¬i - 8 < 8 by omega]

theorem pair_read (m : Bytes) (a x y : W) :
    half (pair m a x y) a = x &&& 65535 ∧ half (pair m a x y) (a+2) = y &&& 65535 ∧
    load32 (pair m a x y) (a+4) = load32 m (a+4) := by
  have fst : half (pair m a x y) a = half (patch m a x 2) a := by
    have one : a-(a+2) = 4294967294 := by
      have h := delta a 0 2
      rw [UInt32.add_zero] at h
      exact h
    have two : a+1-(a+2) = 4294967295 := delta a 1 2
    simp only [half,pair,patch,one,two,show ¬ (4294967294 : W).toNat < 2 by decide,show ¬ (4294967295 : W).toNat < 2 by decide,ite_false]
  refine ⟨fst.trans (patch_half _ _ _),patch_half _ _ _,?_⟩
  rw [pair,unrelated,unrelated]
  · intro i hi
    have v : a+4+i-a = 4+i := by rw [UInt32.add_assoc,UInt32.add_comm a,UInt32.add_sub_cancel]
    rw [v]
    simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_add,UInt32.reduceToNat] at hi ⊢
    omega
  · intro i hi
    have v : a+4+i-(a+2) = 2+i := by
      rw [UInt32.add_assoc,delta,show (4 : W) = 2+2 by decide,UInt32.add_assoc,
        UInt32.add_comm (2 : W) (2+i),UInt32.add_sub_cancel]
    rw [v]
    simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_add,UInt32.reduceToNat] at hi ⊢
    omega

theorem persist_image (m : Bytes) (a id cmd rival now : W) :
    let n := persist m a id cmd rival now
    half n a = id &&& 65535 ∧
    half n (a+2) = (if cmd = 0 then 65535 else rival &&& 65535) ∧
    load32 n (a+4) = (if cmd = 2 then now else load32 m (a+4)) ∧
    ∀ x, ¬x-a < 8 → n x = m x := by
  let w := pair m a id (if cmd = 0 then 65535 else rival)
  have keep (x : W) (h : ¬x-a < 8) : w x = m x := by
    have lo : ¬(x-a).toNat < 2 := by simp only [UInt32.lt_iff_toNat_lt,UInt32.reduceToNat] at h;omega
    have hi : ¬(x-(a+2)).toNat < 2 := by
      simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat] at h ⊢
      have := UInt32.toNat_lt a
      omega
    unfold w pair; rw [patch,ite_eq_right hi,patch,ite_eq_right lo]
  have v := pair_read m a id (if cmd = 0 then 65535 else rival)
  have ids : half w a = id &&& 65535 ∧ half w (a+2) =
      (if cmd = 0 then 65535 else rival &&& 65535) := by
    refine ⟨v.1,v.2.1.trans ?_⟩
    split <;> rfl
  dsimp only
  by_cases z : cmd = 2
  · rw [persist,ite_eq_left z,ite_eq_left z]
    have atByte (i : W) (small : i < 4) :
        store32 w (a+4) now (a+i) = w (a+i) := by
      rw [store32,ite_eq_right]
      rw [delta]
      simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.reduceToNat] at small ⊢
      omega
    refine ⟨?_,?_,Dwell.load_same _ _ _,?_⟩
    · have b := atByte 0 (by decide)
      rw [UInt32.add_zero] at b
      change half (store32 w (a+4) now) a = _
      rw [half,b,atByte 1 (by decide)]
      exact ids.1
    · change half (store32 w (a+4) now) (a+2) = _
      rw [half,atByte 2 (by decide),UInt32.add_assoc,atByte (2+1) (by decide),←UInt32.add_assoc]
      exact ids.2
    · intro x h
      rw [store32,ite_eq_right]
      · exact keep x h
      · simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat] at h ⊢
        have := UInt32.toNat_lt a
        omega
  · rw [persist,ite_eq_right z,ite_eq_right z]
    exact ⟨ids.1,ids.2,v.2.2,keep⟩

-- Bind the three input words to the exact returned election record.
-- The branch condition is the command from settleChoice, not an
-- independently supplied dwell flag.
theorem remember_image {p σ code b n xs z}
    (f : Bool) (r : Choose.Record (Choose.context p σ code b).input xs)
    (ret : Choose.Returned (Choose.context p σ code b) n r z)
    (base : regs b 10 = regs z 27+packet f) (pc : z.pc = (gate f).vote.pc+4) :
    let i := (Choose.context p σ code b).input
    let a := regs b 10+296
    ∃ m, applySave f z = some (stopPC f,m) ∧
      half m a = i (18+r.vote.1.toNat) &&& 65535 ∧
      half m (a+2) = (if r.vote.2 = 0 then 65535 else i (18+r.top.1.toNat) &&& 65535) ∧
      load32 m (a+4) = (if r.vote.2 = 2 then regs z 9 else load32 z.mem (a+4)) ∧
      ∀ x, ¬x-a < 8 → m x = z.mem x := by
  have image := timer_image f z pc
  have at33 : load32 z.mem (regs b 10+132) = r.vote.2 :=
    Option.some.inj (congrArg (fun l : List W => l[33]?) ret.saved)
  have at34 : load32 z.mem (regs b 10+136) = (Choose.context p σ code b).input (18+r.vote.1.toNat) :=
    Option.some.inj (congrArg (fun l : List W => l[34]?) ret.saved)
  have at35 : load32 z.mem (regs b 10+140) = (Choose.context p σ code b).input (18+r.top.1.toNat) :=
    Option.some.inj (congrArg (fun l : List W => l[35]?) ret.saved)
  dsimp only at image
  rw [←base,at33,at34,at35] at image
  exact ⟨_,image,persist_image _ _ _ _ _ _⟩
end GlideRV.Bridge.Glue.Flow
