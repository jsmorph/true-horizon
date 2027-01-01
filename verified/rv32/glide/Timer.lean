import rv32.glide.Epilogue
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 5400000
set_option maxRecDepth 14000

-- Decode the two split incumbent/rival writebacks in stepGlide.
structure Save where
  command : W
  selected : W
  challenger : W
  airport : W
  rival : W
  since : W
  stop : W
  deriving DecidableEq

def writeback (primary : Bool) : Option Save := do
  let a := if primary then primarySave else alternateSave
  let b := if primary then primaryTimer else alternateTimer
  let [.load 14 27 winner 4,.load 15 27 cmd 4,.put 14 27 airport 2,
       .test 1 15 0 alt,.add 15 0 0xffffffff,.put 15 27 absent 2] ←
       (listing a).map (·.map Prod.snd) | none
  let [.load 13 27 runner 4,.add 14 0 2,.put 13 27 rival 2,.test 1 15 14 stop,
       .put 9 27 since 4,.jump done] ← (listing b).map (·.map Prod.snd) | none
  guard (a.pc == (gate primary).vote.pc+4 && alt == b.pc &&
    stop == a.pc+UInt32.ofNat a.app.length && done == stop && absent == rival)
  return ⟨cmd,winner,runner,airport,rival,since,stop⟩

def packet (f : Bool) : W := if f then 44 else 948
def record (f : Bool) := packet f + 296
def stopPC (f : Bool) : W := if f then 0x40103758 else 0x40104192

theorem timer_code (f : Bool) : writeback f = some
    ⟨packet f+132,packet f+136,packet f+140,record f,record f+2,record f+4,stopPC f⟩ := by
  cases f <;> decide +kernel

-- SH stores the low two bytes. Both identifiers and the timer share
-- an eight-byte region, immediately following Selection.
def half (m : Bytes) (a : W) := (m a).toUInt32 ||| (m (a+1)).toUInt32 <<< 8
def pair (m : Bytes) (a id rival : W) := patch (patch m a id 2) (a+2) rival 2
def persist (m : Bytes) (a id cmd rival now : W) :=
  let n := pair m a id (if cmd = 0 then 65535 else rival)
  if cmd = 2 then store32 n (a+4) now else n

-- Read the challenger after SH, as the compiled code does. Treat the
-- timestamp as an unsigned word. A wrap never triggers a reset here.
def save (b : Save) (m : Bytes) (panel now : W) :=
  let id := load32 m (panel+b.selected)
  let cmd := load32 m (panel+b.command)
  let n := patch m (panel+b.airport) id 2
  let w := if cmd = 0 then patch n (panel+b.rival) 0xffffffff 2
    else patch n (panel+b.rival) (load32 n (panel+b.challenger)) 2
  (b.stop,if cmd = 2 then store32 w (panel+b.since) now else w)

def applySave (f : Bool) (s : State) :=
  if s.pc = (gate f).vote.pc+4 then
    (writeback f).map (fun b => save b s.mem (regs s 27) (regs s 9))
  else none

theorem unrelated (m : Bytes) (a b : W) (n : Nat) (x : W)
    (away : ∀ i : W, i < 4 → n ≤ (b+i-a).toNat) :
    load32 (patch m a x n) b = load32 m b := by
  have h := away 0 (by decide)
  rw [UInt32.add_zero] at h
  simp only [load32,patch,ite_eq_right (Nat.not_lt.mpr h),
    ite_eq_right (Nat.not_lt.mpr (away 1 (by decide))),
    ite_eq_right (Nat.not_lt.mpr (away 2 (by decide))),
    ite_eq_right (Nat.not_lt.mpr (away 3 (by decide)))]

theorem timer_image (f : Bool) (s : State) (pc : s.pc = (gate f).vote.pc+4) :
    let p := regs s 27
    let b := p+packet f
    applySave f s = some (stopPC f, persist s.mem (b+296)
      (load32 s.mem (b+136)) (load32 s.mem (b+132)) (load32 s.mem (b+140)) (regs s 9)) := by
  let b := regs s 27 + packet f
  have apart (x : W) : load32 (patch s.mem (b+296) x 2) (b+140) = load32 s.mem (b+140) := by
    apply unrelated
    intro i hi
    rw [UInt32.add_assoc,delta]
    simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat] at hi ⊢
    omega
  have short (m : Bytes) (p : W) : patch m p 0xffffffff 2 = patch m p 65535 2 := by
    funext a
    unfold patch
    split
    · rename_i small
      have h : a-p = 0 ∨ a-p = 1 := by simp only [←UInt32.toNat_inj,UInt32.reduceToNat];omega
      rcases h with h|h <;> rw [h] <;> rfl
    · rfl
  dsimp only
  rw [applySave,ite_eq_left pc,timer_code]
  simp only [Option.map_some,save,record,←UInt32.add_assoc]
  change some (stopPC f, if load32 s.mem (b+132) = 2 then _ else _) = _
  simp only [show regs s 27 + packet f = b from rfl,apart,short,persist,pair]
  by_cases z : load32 s.mem (b+132) = 0 <;> simp only [z,ite_true,ite_false]
end GlideRV.Bridge.Glue.Flow
