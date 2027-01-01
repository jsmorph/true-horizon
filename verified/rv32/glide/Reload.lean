import rv32.glide.Connected
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 4500000
set_option maxRecDepth 13000

def window (f : Bool) := if f then primaryRead else alternateRead
def readPC (f : Bool) : W := if f then 0x40103712 else 0x4010412c

-- Data operations in execution order. The intervening stores are live
-- and must take effect before the following loads.
def reads (f : Bool) : List Op :=
  if f then [.load 15 27 344 4,.load 14 27 342 2,.load 13 27 340 2]
  else [.load 15 27 1248 4,.put 14 27 900 4,.put 13 27 904 4,.load 14 27 1246 2,
        .load 13 27 1244 2,.put 12 27 908 4,.load 12 27 896 2]

theorem read_code (f : Bool) :
    (window f).pc = readPC f ∧
    (window f).pc+UInt32.ofNat (window f).app.length = (gate f).post.pc-(if f then 22 else 38) ∧
    (listing (window f)).map (·.map Prod.snd) = some (reads f) := by
  cases f <;> decide +kernel

def dataStep (s : State) : Op → Option State
  | .load d b k 2 => some (s.setX (reg d) (half s.mem (regs s b+k)))
  | .load d b k 4 => some (s.setX (reg d) (load32 s.mem (regs s b+k)))
  | .put r b k 4 => some {s with mem := store32 s.mem (regs s b+k) (regs s r)}
  | _ => none

def reload (f : Bool) (s : State) : Option State := do
  guard (s.pc == (window f).pc)
  let ops ← listing (window f)
  let t ← (ops.map Prod.snd).foldlM dataStep s
  return {t with pc := (window f).pc + UInt32.ofNat (window f).app.length}

def copyPrefix (s : State) (a : W) :=
  store32 (store32 (store32 s.mem (a+900) (regs s 14)) (a+904) (regs s 13)) (a+908) (regs s 12)

structure Reloaded (f : Bool) (s t : State) : Prop where
  executed : reload f s = some t
  pc : t.pc = (gate f).post.pc-(if f then 22 else 38)
  panel : regs t 27 = regs s 27
  clock : regs t 9 = regs s 9
  source : regs t 18 = regs s 18
  watched : regs t 20 = regs s 20
  count : regs t 24 = regs s 24
  stack : regs t 2 = regs s 2
  incumbent : regs t 13 = half s.mem (regs s 27+record f)
  challenger : regs t 14 = half s.mem (regs s 27+record f+2)
  since : regs t 15 = load32 s.mem (regs s 27+record f+4)
  except : f = false → regs t 12 = half s.mem (regs s 27+896)
  memory : t.mem = if f then s.mem else copyPrefix s (regs s 27)

theorem read_pair (m : Bytes) (a x y z : W) :
    let n := store32 (store32 m (a+900) x) (a+904) y
    half n (a+1244) = half m (a+1244) ∧ half n (a+1246) = half m (a+1246) ∧
    half (store32 n (a+908) z) (a+896) = half m (a+896) := by
  dsimp only
  simp only [half,store32,UInt32.add_assoc,delta]
  simp +decide

theorem reload_image (f : Bool) (s : State) (h : s.pc = readPC f) : ∃ t, Reloaded f s t := by
  obtain ⟨pc,next,ops⟩ := read_code f
  obtain ⟨l,yes,shape⟩ := Option.map_eq_some_iff.mp ops
  have run : reload f s = ((reads f).foldlM dataStep s).map
      (fun t => {t with pc := (gate f).post.pc-(if f then 22 else 38)}) := by
    unfold reload
    rw [h,←pc,yes]
    simp [shape,next]
    cases (reads f).foldlM dataStep s <;> rfl
  cases f
  · obtain ⟨id,rival,excluded⟩ := read_pair s.mem (regs s 27) (regs s 14) (regs s 13) (regs s 12)
    let b := regs s 27
    let m := store32 (store32 s.mem (b+900) (regs s 14)) (b+904) (regs s 13)
    let n := copyPrefix s b
    let d := (((s.setX 15 (load32 s.mem (b+1248))).setX 14 (half m (b+1246))).setX 13
      (half m (b+1244))).setX 12 (half n (b+896))
    let t := {d with mem := n, pc := (gate false).post.pc-38}
    refine ⟨t,⟨run.trans (by rfl),rfl,rfl,rfl,rfl,rfl,rfl,rfl,id,?_,?_,fun _ => excluded,rfl⟩⟩
    · rw [UInt32.add_assoc];exact rival
    · rw [UInt32.add_assoc];rfl
  · let b := regs s 27
    let d := ((s.setX 15 (load32 s.mem (b+344))).setX 14 (half s.mem (b+342))).setX 13 (half s.mem (b+340))
    let t := {d with pc := (gate true).post.pc-22}
    refine ⟨t,⟨run.trans (by rfl),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,by intro no;contradiction,rfl⟩⟩
    · rw [UInt32.add_assoc];rfl
    · rw [UInt32.add_assoc];rfl

theorem Reloaded.outside {f s t} (h : Reloaded f s t) (a : W)
    (sep : ∀ i : W, i = 900 ∨ i = 904 ∨ i = 908 → ¬a-(regs s 27+i) < 4) :
    t.mem a = s.mem a := by
  rw [h.memory]
  split
  · rfl
  · simp only [copyPrefix,store32,ite_eq_right (sep 900 (by decide)),
      ite_eq_right (sep 904 (by decide)),ite_eq_right (sep 908 (by decide))]

end GlideRV.Bridge.Glue.Flow
