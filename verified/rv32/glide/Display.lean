import rv32.glide.SearchRun
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000

def scanState (n i : Nat) (id stale : W) : File :=
  {a1 := UInt32.ofNat n,a2 := id,a3 := stale,a4 := UInt32.ofNat (416+40*i),a5 := UInt32.ofNat i}

def answer : Option Nat → W × W
  | none => (noTarget.pc,0)
  | some i => (judgeGate.pc,UInt32.ofNat (416+40*i))

-- One turn from the actual LW/BNE pair. A hit executes MUL and the
-- address calculation. A miss increments both registers and checks end.
theorem one_round (r p : Bytes) (n i fuel : Nat) (small : i < n) (cap : n ≤ 12) (id stale : W) :
    let x := load32 r (UInt32.ofNat (416+40*i))
    searchRun r p searchOps (fuel+7) (searchOps.drop 12) (scanState n i id stale) =
      if x = id then some (answer (some i))
      else if i+1 = n then some (answer none)
      else searchRun r p searchOps (fuel+2) (searchOps.drop 12) (scanState n (i+1) id x) := by
  let x := load32 r (UInt32.ofNat (416+40*i))
  have head : searchRun r p searchOps (fuel+7) (searchOps.drop 12) (scanState n i id stale) =
      searchRun r p searchOps (fuel+6) (searchOps.drop 13)
        (scanState n i id (load32 r (UInt32.ofNat (416+40*i)+0))) := by rfl
  rw [head,UInt32.add_zero]
  dsimp only
  by_cases eq : x = id
  · rw [ite_eq_left eq,show load32 r (UInt32.ofNat (416+40*i)) = id from eq]
    have b : (id != id) = false := by simp
    have done : searchRun r p searchOps (fuel+6) (searchOps.drop 13) (scanState n i id id) =
        some (judgeGate.pc,UInt32.ofNat i*40+416+0) := by
      change searchRun r p searchOps (fuel+6) ((0x40104356,Op.test 1 13 12 0x4010434a)::searchOps.drop 14) _ = _
      rw [searchRun]
      simp only [executeOp,File.get,scanState,Option.bind_eq_bind,Option.bind,b,
        Bool.false_eq_true,↓reduceIte]
      rfl
    rw [done]
    simp [answer,Nat.mul_comm,UInt32.add_comm,UInt32.mul_comm]
  · rw [ite_eq_right eq]
    have b : (x != id) = true := by simp [eq]
    have more : searchRun r p searchOps (fuel+6) (searchOps.drop 13) (scanState n i id x) =
        searchRun r p searchOps (fuel+5) (searchOps.drop 9) (scanState n i id x) := by
      change searchRun r p searchOps (fuel+6) ((0x40104356,Op.test 1 13 12 0x4010434a)::searchOps.drop 14) _ = _
      rw [searchRun]
      simp only [executeOp,File.get,scanState,Option.bind_eq_bind,Option.bind,b,↓reduceIte]
      rfl
    rw [more]
    have step : searchRun r p searchOps (fuel+5) (searchOps.drop 9) (scanState n i id x) =
        searchRun r p searchOps (fuel+3) (searchOps.drop 11)
          {scanState n i id x with a4 := UInt32.ofNat (416+40*i)+40,a5 := UInt32.ofNat i+1} := by rfl
    rw [step]
    have flag : (UInt32.ofNat i+1 == UInt32.ofNat n) = decide (i+1 = n) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq,←UInt32.toNat_inj,UInt32.toNat_add,UInt32.toNat_ofNat',UInt32.reduceToNat]
      omega
    change searchRun r p searchOps (fuel+3) ((0x40104350,Op.test 0 15 11 noTarget.pc)::searchOps.drop 12) _ = _
    rw [searchRun]
    simp only [executeOp,File.get,scanState,Option.bind_eq_bind,Option.bind,flag]
    by_cases endAt : i+1 = n
    · simp only [endAt,decide_true,↓reduceIte];rfl
    · simp only [endAt,decide_false,↓reduceIte]
      rw [show 416+40*(i+1) = 416+40*i+40 by omega,UInt32.ofNat_add (416+40*i) 40,
        UInt32.ofNat_add i 1]
      rfl

theorem scan_match (r p : Bytes) (n i left fuel : Nat) (id stale : W)
    (cap : n ≤ 12) (sum : i + left + 1 = n) (enough : 7+5*left ≤ fuel) :
    searchRun r p searchOps fuel (searchOps.drop 12) (scanState n i id stale) =
      some (answer (probe r id i (left+1))) := by
  induction left generalizing i fuel stale with
  | zero =>
    have pos : i+1 = n := by omega
    rw [show fuel = (fuel-7)+7 by omega,one_round _ _ _ _ _ (by omega) cap,probe]
    split
    · rfl
    · rfl
  | succ k ih =>
    rw [show fuel = (fuel-7)+7 by omega,one_round _ _ _ _ _ (by omega) cap,probe]
    split
    · rfl
    · rw [ite_eq_right (show i+1 ≠ n by omega)]
      exact ih _ _ _ (by omega) (by omega)

-- Signed BGE with x0 on the left. On admitted counts it branches only
-- for zero. The slot loop begins after nine instructions.
theorem initial_count (r p : Bytes) (id : W) (n fuel : Nat) (bound : n ≤ 12)
    (enough : 7+5*n ≤ fuel) :
    searchRun r p searchOps (fuel+4) (searchOps.drop 5)
      {a1 := UInt32.ofNat n,a2 := id,a5 := 65535} =
      some (answer (probe r id 0 n)) := by
  cases n with
  | zero =>
    change searchRun r p searchOps (fuel+4) ((0x4010433e,Op.test 5 0 11 noTarget.pc)::searchOps.drop 6) _ = _
    rw [searchRun]
    have yes : decide ((UInt32.ofNat 0 ^^^ 0x80000000) ≤ ((0:W) ^^^ 0x80000000)) = true := by decide +kernel
    simp only [executeOp,File.get,Option.bind_eq_bind,Option.bind,Option.pure_def,yes,↓reduceIte,beq_self_eq_true,
      Bool.true_or,answer,probe]
  | succ k =>
    have branch : ∀ j : Fin 12,
        decide ((UInt32.ofNat (j.val+1) ^^^ 0x80000000) ≤ ((0:W) ^^^ 0x80000000)) = false := by
      decide +kernel
    have yes : decide ((UInt32.ofNat (k+1) ^^^ 0x80000000) ≤ ((0:W) ^^^ 0x80000000)) = false :=
      branch ⟨k,by omega⟩
    change searchRun r p searchOps (fuel+4) ((0x4010433e,Op.test 5 0 11 noTarget.pc)::searchOps.drop 6) _ = _
    rw [searchRun]
    simp only [executeOp,File.get,Option.bind_eq_bind,Option.bind,yes,Bool.false_eq_true,↓reduceIte]
    exact scan_match r p (k+1) 0 k fuel id 0 bound (by omega) (by omega)

-- Fixed instruction positions avoid reduction of the entire remaining
-- loop when checking a single transition.
def atIndex (r p : Bytes) (pos fuel : Nat) (s : File) :=
  searchRun r p searchOps fuel (searchOps.drop pos) s

theorem linear_step {r p : Bytes} {pc : W} {op : Op} {s t : File} {fuel : Nat} {rest : Listing}
    (exec : executeOp r p pc s op = some (none,t)) :
    searchRun r p searchOps (fuel+1) ((pc,op)::rest) s = searchRun r p searchOps fuel rest t := by
  rw [searchRun,exec];rfl

theorem read_id (r p : Bytes) (fuel : Nat) :
    atIndex r p 0 (fuel+3) {} =
      atIndex r p 3 fuel {a2 := half p 896,a5 := 65535} := by
  have first : searchOps.drop 0 =
      (0x4010432e,Op.load 12 27 896 2)::(0x40104332,Op.add 15 0 65536)::
      (0x40104334,Op.add 15 15 0xffffffff)::searchOps.drop 3 := by rfl
  let a : File := {a2 := half p 896}
  let b : File := {a with a5 := 65536}
  let c : File := {a with a5 := 65535}
  have x : executeOp r p 0x4010432e {} (.load 12 27 896 2) = some (none,a) := by rfl
  have y : executeOp r p 0x40104332 a (.add 15 0 65536) = some (none,b) := by rfl
  have z : executeOp r p 0x40104334 b (.add 15 15 0xffffffff) = some (none,c) := by
    simp only [executeOp,File.get,File.put,Option.map,Option.bind_eq_bind,Option.bind,b,c,
      show (65536 : W)+0xffffffff = 65535 by decide]
  unfold atIndex
  rw [first,linear_step x,linear_step y,linear_step z]

theorem id_test (r p : Bytes) (id : W) (fuel : Nat) :
    atIndex r p 3 (fuel+2) {a2 := id,a5 := 65535} =
    if id = 65535 then some (answer none)
    else atIndex r p 5 fuel {a1 := sizeWord r,a2 := id,a5 := 65535} := by
  unfold atIndex
  change searchRun r p searchOps (fuel+2) ((0x40104336,Op.test 0 12 15 noTarget.pc)::
    (0x4010433a,Op.load 11 18 412 4)::searchOps.drop 5) _ = _
  rw [searchRun]
  by_cases empty : id = 65535
  · simp only [executeOp,File.get,Option.bind_eq_bind,Option.bind,Option.pure_def,empty,
      beq_self_eq_true,↓reduceIte,Bool.true_or,answer]
  · have no : (id == 65535) = false := by simp [empty]
    simp only [executeOp,File.get,Option.bind_eq_bind,Option.bind,Option.pure_def,no,
      Bool.false_eq_true,empty,↓reduceIte]
    rw [searchRun]
    simp only [executeOp,File.get,File.put,Option.map,Option.bind_eq_bind,Option.bind,Option.pure_def,
      UInt32.zero_add,sizeWord]

theorem start_search (r p : Bytes) (fuel : Nat) (bound : (sizeWord r).toNat ≤ 12)
    (enough : 7+5*(sizeWord r).toNat ≤ fuel) :
    atIndex r p 0 (fuel+9) {} = some (answer (findField r (half p 896))) := by
  rw [read_id,id_test]
  have count := initial_count r p (half p 896) (sizeWord r).toNat fuel bound enough
  rw [UInt32.ofNat_toNat] at count
  have limit : ¬2147483648 ≤ (sizeWord r).toNat := by omega
  simp only [findField,limit,or_false]
  split
  · rfl
  · exact count

theorem search_image (r p : Bytes) (bound : (sizeWord r).toNat ≤ 12) :
    listing searchBlock = some searchOps ∧
      atIndex r p 0 96 {} = some (answer (findField r (half p 896))) :=
  ⟨lookup_code.2.2.1,start_search r p 87 bound (by omega)⟩

-- Binary32 magnitudes near 90000 have exponent 16 and spacing 1/128.
-- For the local negative grid, encoding d adds the sign and exponent
-- and subtracts the implicit leading bit of the significand.
theorem linked_limit (score : W) (lo : 1820000000 < score.toNat) (hi : score.toNat ≤ 1820000010) :
    boundary.word = some 0xc7afc800 ∧ Fill.gate 65535 ⟨0,score,2,3⟩ = 1 ∧
    Target.mask score 45 = 1 ∧ ∀ d, DisplayAtLimit score d →
      (visibleHeight (UInt32.ofNat (0xc7000000+d)) = true ↔ 1820000009 ≤ score.toNat) := by
  obtain ⟨fill,tgt,_,_⟩ := screen_edge score lo hi
  refine ⟨guard_code.2.1,fill,tgt,?_⟩
  rintro d ⟨i,num,feet⟩
  unfold RoundIndex at num feet
  simp only [visibleHeight,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    UInt32.lt_iff_toNat_lt,UInt32.le_iff_toNat_le,UInt32.toNat_ofNat',UInt32.reduceToNat]
  omega
end GlideRV.Bridge.Glue.Flow
