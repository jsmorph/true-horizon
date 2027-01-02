import rv32.glide.ScoreSpare
import rv32.glide.Survey
open P4
namespace GlideRV.Bridge.Glue.Flow.SpareReturn
set_option maxHeartbeats 10000000
set_option maxRecDepth 35000

variable {p : Platform} {σ : Nat → W} {code : Code} {s u : State} {xs : List W}
abbrev FC := Field.context p σ code s

-- The native field packet is nine words at sp+76. Four scratch words
-- are below sp. The saved frame words at 152/156 cannot be touched.
theorem field_apart (arg : regs s 10 = regs s 2+76) (k : W)
    (live : 112 ≤ k.toNat ∧ k.toNat < 656) (i : Nat) (hi : i < (Field.context p σ code s).size) :
    ¬ regs s 2+k-(Field.context p σ code s).slot i < 4 := by
  change i < 13 at hi
  by_cases h : i < 9
  · simp only [Field.context,Context.slot,h,ite_true,arg,UInt32.add_assoc,delta]
    simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat,UInt32.toNat_ofNat']
    omega
  · simp only [Field.context,Context.slot,h,ite_false,UInt32.add_assoc,delta]
    change ¬k-(4294967280+UInt32.ofNat (4*(i-9))) < 4
    simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat,UInt32.toNat_ofNat']
    omega

theorem field_word {r : Field.Record (Field.context p σ code s).input xs}
    (ret : Field.Returned (Field.context p σ code s) (Field.steps xs.length) r u)
    (arg : regs s 10 = regs s 2+76) (k : W) (live : 112 ≤ k.toNat ∧ k.toNat+4 ≤ 656) :
    load32 u.mem (regs s 2+k) = load32 s.mem (regs s 2+k) := by
  have same (j : W) (hj : j.toNat < 4) :
      u.mem (regs s 2+(k+j)) = s.mem (regs s 2+(k+j)) := by
    apply ret.outside
    intro i hi
    apply field_apart (p:=p) (σ:=σ) (code:=code) arg _ _ i hi
    rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  have h0 := same 0 (by decide)
  rw [UInt32.add_zero] at h0
  simp only [load32,UInt32.add_assoc,h0,same 1 (by decide),same 2 (by decide),same 3 (by decide)]

theorem field_pair {r : Field.Record (Field.context p σ code s).input xs}
    (ret : Field.Returned (Field.context p σ code s) (Field.steps xs.length) r u)
    (arg : regs s 10 = regs s 2+76) (fp : Guard.FP) :
    WorkerScore.score ⟨u,fp⟩ = r.margin.1 ∧ WorkerScore.along ⟨u,fp⟩ = r.margin.2 := by
  have h := ret.saved
  change [_,_,_,_,_,_,_,_,_] = [_,_,_,_,_,_,_,r.margin.1,r.margin.2] at h
  simp only [List.cons.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,score,along,_⟩ := h
  change load32 u.mem ((Field.context p σ code s).slot 7) = r.margin.1 at score
  change load32 u.mem ((Field.context p σ code s).slot 8) = r.margin.2 at along
  have a : (Field.context p σ code s).slot 7 = regs s 2+104 := by
    change regs s 10+28 = _
    rw [arg,UInt32.add_assoc]
    rfl
  have b : (Field.context p σ code s).slot 8 = regs s 2+108 := by
    change regs s 10+32 = _
    rw [arg,UInt32.add_assoc]
    rfl
  rw [a] at score
  rw [b] at along
  change load32 u.mem (regs u 2+104) = _ ∧ load32 u.mem (regs u 2+108) = _
  rw [ret.stack]
  exact ⟨score,along⟩

theorem field_entry {r : Field.Record (Field.context p σ code s).input xs} {field : W} {fp : Guard.FP}
    (ret : Field.Returned (Field.context p σ code s) (Field.steps xs.length) r u)
    (arg : regs s 10 = regs s 2+76) (frame : Frame ⟨s,fp⟩ field) :
    Frame ⟨u,fp⟩ field := by
  have sp : u.x 2 = s.x 2 := ret.stack
  have ptr : u.x 9 = s.x 9 := ret.preserved 9 (by decide) (by decide)
  constructor
  · change (u.x 9).toNat+16 ≤ 2^32
    rw [ptr];exact frame.room
  · change (u.x 2).toNat+160 ≤ (u.x 9).toNat
    rw [sp,ptr];exact frame.apart
  · change u.x 9 = field+12
    rw [ptr];exact frame.ptr
  · change load32 u.mem (u.x 2+156) = back.pc
    rw [sp]
    exact (field_word ret arg 156 (by decide)).trans frame.link
  · change load32 u.mem (u.x 2+152) = field
    rw [sp]
    exact (field_word ret arg 152 (by decide)).trans frame.owner

-- The score inputs are derived from the actual native controller stores
-- and the field rule, not introduced as a fresh C++ rounding input.
theorem field_to_score (s : State) (fp : Guard.FP) (field : W)
    (frame : Frame ⟨s,fp⟩ field) (arg : regs s 10 = regs s 2+76)
    (link : s.x 1 = WorkerScore.entry)
    (fieldCode : Field.Installed code) (pc : s.pc = Field.address) (aligned : Address s)
    (layout : Layout (Field.context p σ code s)) (xs : List W)
    (samples : Samples (Field.context p σ code s) xs)
    (domain : FieldDomain (Field.context p σ code s).input xs) :
    let c := Field.context p σ code s
    ∃ (r : Field.Record c.input xs) (u : State),
      Field.Returned c (Field.steps xs.length) r u ∧ Judgement c.input xs r ∧
      u.pc = WorkerScore.entry ∧ Frame ⟨u,fp⟩ field ∧
      WorkerScore.score ⟨u,fp⟩ = r.margin.1 ∧ WorkerScore.along ⟨u,fp⟩ = r.margin.2 := by
  obtain ⟨r,u,ret,judge⟩ := clearance_image p σ code s fieldCode pc aligned layout xs samples domain
  have pair := field_pair ret arg fp
  exact ⟨r,u,ret,judge,ret.pc.trans link,field_entry ret arg frame,pair.1,pair.2⟩

end GlideRV.Bridge.Glue.Flow.SpareReturn
