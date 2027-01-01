import rv32.glide.Display
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxRecDepth 16000
set_option maxHeartbeats 2900000

variable {m r : Bytes} {d s : State} {off : Nat} {b : Channel.Box Bytes}

def view (d : State) : Bytes := fun i => d.mem (regs d 18+i)
def panelAt (d : State) : Bytes := fun i => d.mem (regs d 27+i)

def SameResult (x y : Bytes) := ∀ k : W, k.toNat < 960 → x k = y k

theorem SameResult.word {x y : Bytes} (h : SameResult x y) (k : W) (lim : k.toNat ≤ 956) :
    load32 x k = load32 y k := by
  rw [load32,load32,h k (by omega),
    h (k+1) (by rw [UInt32.toNat_add];simp only [UInt32.reduceToNat];omega),
    h (k+2) (by rw [UInt32.toNat_add];simp only [UInt32.reduceToNat];omega),
    h (k+3) (by rw [UInt32.toNat_add];simp only [UInt32.reduceToNat];omega)]

theorem SameResult.probes {x y : Bytes} (h : SameResult x y) (id : W) (i n : Nat)
    (lim : i+n ≤ 12) : probe x id i n = probe y id i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [probe,probe,h.word _ (by rw [UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega)];omega),ih _ (by omega)]

theorem SameResult.find {x y : Bytes} (h : SameResult x y) (id : W) (lim : (sizeWord y).toNat ≤ 12) :
    findField x id = findField y id := by
  have size : sizeWord x = sizeWord y := h.word 412 (by decide)
  rw [findField,findField,size,h.probes id 0 _ (by omega)]

-- Either the last coordinate branch, or one of the earlier branches
-- that goes straight to the listed search. The other two fallthroughs
-- enter floating-point ROM sequences outside this projection.
def Entry (d : State) :=
  d.pc = targetFork.pc ∨ (d.pc = absentFork.pc ∧ view d 896 = 0) ∨
    (d.pc = latitudeFork.pc ∧ regs d 10 < 0x80000000)

-- Zero denotes the search arm. It does not stand for a write to x10.
def direction (d : State) : W := if d.pc = targetFork.pc then regs d 10 else 0

def enterSearch (d : State) : Bool :=
  (d.pc == targetFork.pc && (listing targetFork).map (·.map Prod.snd) ==
    some [.test 5 10 0 searchBlock.pc,.add 20 18 920]) ||
  (d.pc == absentFork.pc && (listing absentFork).map (·.map Prod.snd) ==
    some [.load 15 18 896 1,.test 0 15 0 searchBlock.pc] && view d 896 == 0) ||
  (d.pc == latitudeFork.pc && (listing latitudeFork).map (·.map Prod.snd) ==
    some [.test 5 10 0 searchBlock.pc] && decide (regs d 10 < 0x80000000))

theorem enter_image (d : State) : enterSearch d = true ↔ Entry d := by
  rw [enterSearch,lookup_code.1,shortcuts_code.1,shortcuts_code.2.1]
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_self_eq_true,and_true,beq_iff_eq,
    decide_eq_true_eq,Entry,or_assoc]

theorem absent_image (held : Held m b r) (stable : Kept m d) (base : regs d 18 = load32 m current)
    (pc : d.pc = absentFork.pc) (clear : r 896 = 0) :
    enterSearch d = true ∧ direction d = 0 := by
  refine ⟨(enter_image d).2 (.inr (.inl ⟨pc,?_⟩)),?_⟩
  · rw [view,base,stable 896 (by decide),held.data 896 (by decide),clear]
  · rw [direction,pc,ite_eq_right shortcuts_code.2.2.2.1]

theorem latitude_image (pc : d.pc = latitudeFork.pc) (no : regs d 10 < 0x80000000) :
    enterSearch d = true ∧ direction d = 0 := by
  refine ⟨(enter_image d).2 (.inr (.inr ⟨pc,no⟩)),?_⟩
  rw [direction,pc,ite_eq_right shortcuts_code.2.2.2.2]

-- Run the integer search on relative addresses, then map the actual
-- stop PC and relative x20 back to the selected result offset.
def picked (d : State) : Option Nat := do
  if direction d < 0x80000000 then
    let (pc,k) ← atIndex (view d) (panelAt d) 0 96 {}
    guard (pc == judgeGate.pc)
    return k.toNat
  else return 920

theorem picked_image (d : State) (same : SameResult (view d) r) (lim : (sizeWord r).toNat ≤ 12) :
    picked d = locate r (half (panelAt d) 896) (direction d) := by
  have size : sizeWord (view d) = sizeWord r := same.word 412 (by decide)
  have run := (search_image (view d) (panelAt d) (by rw [size];exact lim)).2
  let id := half (panelAt d) 896
  rw [same.find _ lim] at run
  unfold picked locate
  split
  · rw [run]
    cases eq : findField r (half (panelAt d) 896) with
    | none => rfl
    | some j =>
      have found := first_match r id 0 (sizeWord r).toNat
      have hit : findField r id = some j := eq
      unfold findField at hit
      split at hit
      · contradiction
      rw [hit] at found
      have small := found.2.1
      change some (UInt32.ofNat (416+40*j)).toNat = some (416+40*j)
      rw [UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  · rfl

def choice (d : State) : Option Nat := do
  let k ← picked d
  guard (visibleHeight (load32 (view d) (UInt32.ofNat k+12)))
  return k

theorem choice_image (held : Held m b r) (stable : Kept m d) (base : regs d 18 = load32 m current)
    (lim : (sizeWord r).toNat ≤ 12) :
    choice d = judgedField r (half (panelAt d) 896) (direction d) ∧
    ∀ k, choice d = some k → Place r k := by
  have same : SameResult (view d) r := by
    intro i hi
    rw [view,base]
    exact (stable i hi).trans (held.data i hi)
  unfold choice judgedField
  rw [picked_image d same lim]
  cases pos : locate r (half (panelAt d) 896) (direction d) with
  | none => exact ⟨rfl,fun _ bad => by contradiction⟩
  | some k =>
    have valid := located lim pos
    have small := valid.bound
    have read := same.word (UInt32.ofNat k+12) (by
      simp only [UInt32.toNat_add,UInt32.toNat_ofNat',UInt32.reduceToNat];omega)
    simp only [Option.bind_eq_bind,Option.bind,read]
    refine ⟨True.intro,?_⟩
    intro j h
    unfold guard at h
    split at h
    · contradiction
    · change some k = some j at h
      cases Option.some.inj h;exact valid

def flag (d : State) (v : W) := patch d.mem (regs d 27+898) v 1

-- All ten field words are loaded before the timer reader. Their
-- values only feed the panel copy. x20 is the field pointer.
def loadField (d : State) (k : Nat) : Option State := do
  let ops ← listing judgeGate
  let ptr := regs d 18+UInt32.ofNat k
  let start := {d.setX 20 ptr with mem := flag d 1}
  let u ← ((ops.map Prod.snd).drop 7).foldlM dataStep start
  return {u with pc := judgeGate.pc+66}

def display (d : State) : Option State := do
  guard (enterSearch d)
  match choice d with
  | none => return {d with mem := flag d 0,pc := 0x401039be}
  | some k => loadField d k

structure Seen (d u : State) (k : Nat) : Prop where
  ran : display d = some u
  pc : u.pc = readPC false
  panel : regs u 27 = regs d 27
  base : regs u 18 = regs d 18
  field : regs u 20 = regs d 18+UInt32.ofNat k
  count : regs u 24 = regs d 24
  clock : regs u 9 = regs d 9
  sp : regs u 2 = regs d 2
  store : u.mem = flag d 1

theorem display_image (pc : Entry d) (yes : choice d = some off) : ∃ u, Seen d u off := by
  have ops := guard_code.2.2.2.2.2
  obtain ⟨l,listed,shape⟩ := Option.map_eq_some_iff.mp ops
  let ptr := regs d 18+UInt32.ofNat off
  let a := {d.setX 20 ptr with mem := flag d 1}
  let w := fun (i : W) => load32 a.mem (ptr+i)
  let v := (((((a.setX 14 (w 0)).setX 13 (w 4)).setX 12 (w 8)).setX 31 (w 12)).setX 30 (w 16))
  let u := (((((v.setX 29 (w 20)).setX 28 (w 24)).setX 17 (w 28)).setX 16 (w 32)).setX 10 (w 36))
  refine ⟨{u with pc := judgeGate.pc+66},⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  simp only [display,(enter_image d).2 pc,guard,↓reduceIte,Option.bind_eq_bind,Option.bind,
    Option.pure_def,yes,loadField,listed,shape]
  rfl

theorem not_judged (pc : Entry d) (no : choice d = none) :
    display d = some {d with mem := flag d 0,pc := 0x401039be} := by
  rw [display,(enter_image d).2 pc,no];rfl

-- The flag byte and three copy-prefix stores must miss the held object.
-- This is an address condition. No post-store state or field address is
-- taken as input to the conclusion.
theorem entry_image (held : Held m b r) (stable : Kept m d) (base : regs d 18 = load32 m current)
    (lim : (sizeWord r).toNat ≤ 12) (pc : Entry d)
    (yes : judgedField r (half (panelAt d) 896) (direction d) = some off)
    (safe : ∀ k : W, k.toNat < 960 → ∀ i : W, i = 898 ∨ i = 900 ∨ i = 904 ∨ i = 908 →
      ¬load32 m current+k-(regs d 27+i) < 4) :
    Place r off ∧ ∃ u s, Seen d u off ∧ Reloaded false u s ∧
      Kept m s ∧ regs s 20 = load32 m current+UInt32.ofNat off ∧ regs s 24 = regs d 24 ∧
      regs s 27 = regs d 27 ∧ regs s 9 = regs d 9 := by
  obtain ⟨eq,legal⟩ := choice_image held stable base lim
  have ok := eq.trans yes
  obtain ⟨u,seen⟩ := display_image pc ok
  obtain ⟨s,h⟩ := reload_image false u seen.pc
  have same : Kept m u := by
    intro k hk
    have sep := safe k hk 898 (by decide)
    simp only [UInt32.lt_iff_toNat_lt,UInt32.reduceToNat] at sep
    rw [seen.store,flag,patch,ite_eq_right (by omega),stable k hk]
  refine ⟨legal off ok,u,s,seen,h,h.kept same ?_,?_,h.count.trans seen.count,
    h.panel.trans seen.panel,h.clock.trans seen.clock⟩
  · intro k hk i hi
    rw [seen.panel]
    exact safe k hk i (.inr hi)
  · rw [h.watched,seen.field,base]

-- Layout and installation obligations at the destination comparison.
-- The host does not choose an offset, a chooser state, an updated
-- timestamp, a seconds word or the outcome of the target branch.
structure UI (p : Platform) (σ : Nat → W) (code : Code) (e : Environment) (d : State)
    (ptr : W) : Prop where
  pc : Entry d
  base : regs d 18 = ptr
  count : regs d 24 = ptr+412
  safe : ∀ k : W, k.toNat < 960 → ∀ i : W, i = 898 ∨ i = 900 ∨ i = 904 ∨ i = 908 →
    ¬ptr+k-(regs d 27+i) < 4
  normal : ∀ i, scratch false i → Stream.Readable p (regs d 27+UInt32.ofNat i)
  apart : ∀ i, scratch false i → ∀ k : W, k.toNat < 960 → ¬ptr+k-(regs d 27+UInt32.ofNat i) < 4
  isolated : IsolatedUI e (regs d 27) (regs d 2) ptr
  memory : ∀ k u s, Seen d u k → Reloaded false u s → SourceMemory p σ code s ptr
  packages : Alternate.Loaded code
  calls : Loaded (gate false) code
  fill : Fill.Installed code
  rank : Rank.Installed code
  chooser : Choose.Installed code
  quantizer : QuantCode code
  args : WatchArgs.Loaded code
  program : WatchCode code

variable {p : Platform} {σ : Nat → W} {code : Code} {e : Environment}

-- The final memory contracts are stated only on the reached state.
-- Rejection needs no history, score provenance or notification setup.
def Outcome (p : Platform) (σ : Nat → W) (code : Code) (e : Environment)
    (m r : Bytes) (s w u z : State) (ys : List Fill.Cell) (k : Nat) :=
  let score := load32 r (UInt32.ofNat k+24)
  (¬InRange score →
    (∀ x, regs x 10 = regs w 21 →
      let c := Target.context p σ code (entered forward.watch x)
      Layout c ∧ Pool (load32 m current) c) →
    ∃ t, Path p σ code w t ∧ t.pc = rejected ∧
      load32 t.mem (regs w 21+4) = 0 ∧ load32 t.mem (regs w 21+16) = 0) ∧
  (InRange score → WatchMemory p σ code w (load32 m current) score →
    ∀ (j : Trip p σ code) (v : Values), Origin j v r k →
    (∀ x ∈ fields r, Fill.Allowed (regs s 12) x → ∃ other : Trip p σ code, Carries other.score x.score) →
    Installed code → Includes setupCode code → Includes restCode code →
    Ceiling v.seconds (regs w 11) ∧ ∃ (obs : Observation p σ code) (i t : State),
      obs.current = j ∧ obs.keys = ys.map Fill.Cell.key ∧ obs.ballot = u ∧
      Path p σ code s obs.ballot ∧ run p σ code (Choose.steps obs.keys.length) obs.ballot = some z ∧
      Between p σ code e z w ∧ Path p σ code w t ∧ Judged obs i t)

theorem ui_image (held : Held m b r) (stable : Kept m d) (lim : (sizeWord r).toNat ≤ 12)
    (ui : UI p σ code e d (load32 m current)) :
    match judgedField r (half (panelAt d) 896) (direction d) with
    | none => display d = some {d with mem := flag d 0,pc := 0x401039be}
    | some k =>
      Place r k ∧ ∃ x s a ys os u z w, Seen d x k ∧ Reloaded false x s ∧
        Transit p σ code e m r s k a ys os u z w ∧ Outcome p σ code e m r s w u z ys k := by
  cases h : judgedField r (half (panelAt d) 896) (direction d) with
  | none =>
    exact not_judged ui.pc ((choice_image held stable ui.base lim).1.trans h)
  | some k =>
    obtain ⟨place,x,s,seen,read,kept,ptr,count,panel,_⟩ :=
      entry_image held stable ui.base lim ui.pc h ui.safe
    have inputs : Inputs p code s false (load32 m current) := by
      refine ⟨ui.packages,read.pc,count.trans ui.count,?_,?_⟩
      · rw [panel];exact ui.normal
      · rw [panel];exact ui.apart
    have isolated : IsolatedUI e (regs s 27) (regs s 2) (load32 m current) := by
      rw [panel,read.stack,seen.sp];exact ui.isolated
    have mem := ui.memory k x s seen read
    obtain ⟨a,ys,os,u,z,w,tr⟩ := transit_image held kept inputs ui.calls ui.fill ui.rank ui.chooser mem
      place ptr ui.quantizer isolated
    refine ⟨place,x,s,a,ys,os,u,z,w,seen,read,tr,?_,?_⟩
    · intro invalid src
      exact (held_target (σ:=σ) held tr.source ui.args tr.pc ui.program k place tr.field src).2
        (fun ok => invalid ⟨ok.1,ok.2.1⟩)
    · intro valid watch j v origin offers controller setup body
      have result := origin.watch tr held ui.args ui.program mem watch ui.chooser offers controller setup body
      exact ⟨result.1,result.2.2 valid⟩
end GlideRV.Bridge.Glue.Flow
