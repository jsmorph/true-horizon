import rv32.glide.Linkage
import rv32.glide.Screen
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 5800000
set_option maxRecDepth 18000

-- x10 is the signed result of the preceding destination match.
-- The branch picks either the separate destination or fieldOf.
def searchBlock : Slice := ⟨0x4010432e,glideApp% 0x4010432e 60,glideElf% 0x4010432e 60⟩
def absentFork : Slice := ⟨0x40104064,glideApp% 0x40104064 8,glideElf% 0x40104064 8⟩
def latitudeFork : Slice := ⟨0x401040ae,glideApp% 0x401040ae 4,glideElf% 0x401040ae 4⟩
def targetFork : Slice := ⟨0x401040e2,glideApp% 0x401040e2 8,glideElf% 0x401040e2 8⟩
def judgeGate : Slice := ⟨0x401040ea,glideApp% 0x401040ea 66,glideElf% 0x401040ea 66⟩
def noTarget : Slice := ⟨0x401043d8,glideApp% 0x401043d8 8,glideElf% 0x401043d8 8⟩
def boundary : Slice := ⟨0x401e0d0c,glideApp% 0x401e0d0c 4,dataWord% 0x401e0d0c⟩

def searchOps : List (W × Op) := [
      (0x4010432e,.load 12 27 896 2),(0x40104332,.add 15 0 65536),
      (0x40104334,.add 15 15 0xffffffff),(0x40104336,.test 0 12 15 noTarget.pc),
      (0x4010433a,.load 11 18 412 4),(0x4010433e,.test 5 0 11 noTarget.pc),
      (0x40104342,.add 14 18 416),(0x40104346,.add 15 0 0),(0x40104348,.jump 0x40104354),
      (0x4010434a,.add 15 15 1),(0x4010434c,.add 14 14 40),
      (0x40104350,.test 0 15 11 noTarget.pc),(0x40104354,.load 13 14 0 4),
      (0x40104356,.test 1 13 12 0x4010434a),(0x4010435a,.add 14 0 40),
      (0x4010435e,.other 20),(0x40104362,.add 20 20 416),(0x40104366,.sum 20 20 18),
      (0x40104368,.jump judgeGate.pc)]

-- Pin all branch destinations and the signed count comparison. Pin the
-- multiply, floating comparison and loads that the effect decoder erases.
theorem shortcuts_code :
    (listing absentFork).map (·.map Prod.snd) =
      some [.load 15 18 896 1,.test 0 15 0 searchBlock.pc] ∧
    (listing latitudeFork).map (·.map Prod.snd) =
      some [.test 5 10 0 searchBlock.pc] ∧
    absentFork.pc ≠ latitudeFork.pc ∧ absentFork.pc ≠ targetFork.pc ∧
    latitudeFork.pc ≠ targetFork.pc := by
  decide +kernel

theorem lookup_code :
    (listing targetFork).map (·.map Prod.snd) = some
      [.test 5 10 0 searchBlock.pc,.add 20 18 920] ∧ targetFork.pc+8 = judgeGate.pc ∧
    (listing searchBlock) = some searchOps ∧
    (Dwell.unpack (searchBlock.app.drop 48)).head? = some 0x02e78a33 ∧
    (listing noTarget).map (·.map Prod.snd) = some [.put 0 27 898 1,.jump 0x401039be] := by
  decide +kernel

theorem guard_code :
    boundary.ok 4 = true ∧ boundary.word = some 0xc7afc800 ∧
    judgeGate.pc+66 = 0x4010412c ∧
    Dwell.unpack (judgeGate.app.take 20) =
      [0x401e17b7,0xd0c7a787,0x00ca2707,0xa0e797d3,0x2c078f63] ∧
    0x401e1000 + sext 12 0xd0c = boundary.pc ∧
    (listing judgeGate).map (·.map Prod.snd) = some [
      .add 15 0 0x401e1000,.same,.same,.other 15,.test 0 15 0 noTarget.pc,
      .add 15 0 1,.put 15 27 898 1,.load 14 20 0 4,.load 13 20 4 4,.load 12 20 8 4,
      .load 31 20 12 4,.load 30 20 16 4,.load 29 20 20 4,.load 28 20 24 4,
      .load 17 20 28 4,.load 16 20 32 4,.load 10 20 36 4] := by
  decide +kernel

-- The search reads the word at the front of each 40-byte row. The
-- compiled signed test only checks positivity, with no capacity cap.
def probe (r : Bytes) (id : W) (i : Nat) : Nat → Option Nat
  | 0 => none
  | left+1 =>
    if load32 r (UInt32.ofNat (416+40*i)) = id then some i
    else probe r id (i+1) left

def findField (r : Bytes) (id : W) :=
  if id = 65535 ∨ 2147483648 ≤ (sizeWord r).toNat then none
  else probe r id 0 (sizeWord r).toNat

def locate (r : Bytes) (id sign : W) :=
  if sign < 0x80000000 then (findField r id).map (fun i => 416+40*i) else some 920

-- FLT.S with the fixed negative threshold as its first operand.
-- Both NaN signs fail. Negative zero and positive infinity pass.
def visibleHeight (bits : W) : Bool :=
  bits ≤ 0x7f800000 || (0x80000000 ≤ bits && bits < 0xc7afc800)

def judgedField (r : Bytes) (id sign : W) : Option Nat := do
  let off ← locate r id sign
  guard (visibleHeight (load32 r (UInt32.ofNat off+12)))
  return off

def FirstMatch (r : Bytes) (id : W) (i n : Nat) (result : Option Nat) :=
  match result with
  | none => ∀ k, i ≤ k → k < i+n → load32 r (UInt32.ofNat (416+40*k)) ≠ id
  | some j => i ≤ j ∧ j < i+n ∧ load32 r (UInt32.ofNat (416+40*j)) = id ∧
      ∀ k, i ≤ k → k < j → load32 r (UInt32.ofNat (416+40*k)) ≠ id

theorem first_match (r : Bytes) (id : W) (i n : Nat) : FirstMatch r id i n (probe r id i n) := by
  induction n generalizing i with
  | zero => intro k a b;omega
  | succ n ih =>
    rw [probe]
    split
    · rename_i hit
      exact ⟨Nat.le_refl _,by omega,hit,fun k lo hi => by omega⟩
    · rename_i miss
      have step := ih (i+1)
      cases eq : probe r id (i+1) n with
      | none =>
        rw [eq] at step
        intro k lo hi
        by_cases h : k = i
        · subst k;exact miss
        · exact step k (by omega) (by omega)
      | some j =>
        rw [eq] at step
        obtain ⟨lo,hi,hit,earlier⟩ := step
        refine ⟨by omega,by omega,hit,?_⟩
        intro k a b
        by_cases h : k = i
        · subst k;exact miss
        · exact earlier k (by omega) b

theorem located {r : Bytes} {id sign : W} {off : Nat} (bound : (sizeWord r).toNat ≤ 12)
    (whereAt : locate r id sign = some off) : Place r off := by
  unfold locate at whereAt
  split at whereAt
  · obtain ⟨j,found,pos⟩ := Option.map_eq_some_iff.mp whereAt
    unfold findField at found
    split at found
    · contradiction
    · have choice := first_match r id 0 (sizeWord r).toNat
      rw [found] at choice
      exact .inr ⟨j,by rw [length,ite_eq_left bound];simpa only [Nat.zero_add] using choice.2.1,pos.symm⟩
  · exact .inl (Option.some.inj whereAt).symm

-- Synthetic result with count 13. Twelve zero IDs are followed by the
-- word 42 at byte 896, immediately beyond the last legal row.
def oversized : Bytes := fun a => if a = 412 then 13 else if a = 896 then 42 else 0

theorem overread :
    sizeWord oversized = 13 ∧ length oversized = 0 ∧
    findField oversized 42 = some 12 ∧ judgedField oversized 42 0 = some 896 ∧
    ¬Place oversized 896 := by
  have h : sizeWord oversized = 13 ∧ length oversized = 0 ∧
      findField oversized 42 = some 12 ∧ judgedField oversized 42 0 = some 896 := by decide +kernel
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  unfold Place
  rw [h.2.1]
  simp

end GlideRV.Bridge.Glue.Flow
