module
public import checks.Approach
public import checks.Turns
public import checks.Junction
public import checks.Passage
public import checks.Stepper
public import checks.Readout
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.Flight
open Wasm

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure Files where
  junction : Wasm.Module
  turns : Wasm.Module
  gates : Wasm.Module
  approach : Wasm.Module
  control : Wasm.Module
  display : Wasm.Module

structure Contracts (w : Files) : Prop where
  junction : Junction.Behavior w.junction
  turns : Turns.Behavior w.turns
  gates : Passage.Behavior w.gates
  approach : Approach.Behavior w.approach
  control : Stepper.Behavior w.control
  display : Readout.Behavior w.display
  gateAPI : Passage.API w.gates
  approachAPI : Approach.API w.approach

-- Angle conversions are host inputs. The protection and tangent results
-- hold even for inconsistent sine/cosine data inside the numeric bounds.
structure Turn where
  exit : UInt64
  kind : UInt64
  coded : UInt64
  fallback : UInt64
  radial : UInt64
  right : UInt64
  flyOver : UInt64
  map : UInt64
  speed : UInt64
  sine : UInt64
  den : UInt64
  prior : UInt64
  following : UInt64
  hv : speed.toNat ≤ 1000000
  hs : sine.toNat ≤ 1000000
  hd : den.toNat ≤ 2000000

def Plan (w : Files) (e : HostEnv Unit) (s : Store Unit) (t : Turn) (gap lead : UInt64) : Prop :=
  ∃ course raw : UInt64,
    Call w.junction e s "legBearing" (t.kind,t.coded,t.fallback,t.radial,t.right) course ∧
    BearingModel t.kind t.coded t.fallback t.radial t.right course ∧
    Call w.junction e s "turnGap" (t.exit,course) gap ∧ GapModel t.exit course gap ∧
    Call w.turns e s "turnLead" (t.speed,t.sine,t.den) raw ∧
    LeadModel t.speed.toNat t.sine.toNat t.den.toNat raw.toNat ∧
    Call w.junction e s "leadWindow" (gap,t.flyOver,t.map,raw,t.prior,t.following) lead ∧
    WindowModel gap t.flyOver t.map raw t.prior t.following lead ∧
    (t.flyOver = 1 ∨ t.map = 1 ∨ course = t.exit → lead = 0)

theorem plan {w : Files} (c : Contracts w) (e : HostEnv Unit) (s : Store Unit) (t : Turn) :
    ∃ g l, Plan w e s t g l ∧ l.toNat ≤ 11000000 := by
  obtain ⟨out,heading,bearing⟩ := c.junction.course e s t.kind t.coded t.fallback t.radial t.right
  obtain ⟨g,turn,delta⟩ := c.junction.delta e s t.exit out
  obtain ⟨r,raw,model⟩ := c.turns.lead e s t.speed t.sine t.den t.hv t.hs t.hd
  obtain ⟨l,window,bound⟩ := c.junction.lead e s g t.flyOver t.map r t.prior t.following
  refine ⟨g,l,⟨out,r,heading,bearing,turn,delta,raw,model,window,bound,?_⟩,
    Nat.le_trans bound.2.1 model.2⟩
  intro stop
  have reason : g.toNat = 0 ∨ 360000 ≤ g.toNat ∨ t.flyOver = 1 ∨ t.map = 1 := by
    rcases stop with ho | hm | same
    · exact Or.inr (Or.inr (Or.inl ho))
    · exact Or.inr (Or.inr (Or.inr hm))
    · unfold GapModel at delta
      split at delta
      · simp [delta.2.2.mpr same.symm]
      · simp [delta]
  apply UInt64.toNat_inj.mp
  rw [bound.1,ite_eq_left reason]
  rfl

-- Evidence at each visit is allowed to depend on the entry state.
-- No precomputed Boolean "done" field, and no unverified look-ahead
-- that selects the final row.
inductive Observation where
  | fix (t : Turn) (along range : UInt64)
  | climb (target distance : UInt64)
  | intercept (t : Turn) (next line cross : UInt64) (hx : cross.toNat ≤ 800000000000000)
  | manual
  | arc (t : Turn) (angle distance : UInt64)
  | hold (term start outbound lead along range target : UInt64) (hl : lead.toNat ≤ 11000000)

-- Memory consists of phase, saturated lap flag and retained low.
-- A visit consumes the last phase and lap and returns the new ones.
def Dispatch (w : Files) (e : HostEnv Unit) (s : Store Unit) (old : Cursor)
    (mode alt : UInt64) (obs : Observation) (a phase lap : UInt64) : Prop :=
  match obs with
  | .fix t x d => ∃ g l, Plan w e s t g l ∧ Call w.gates e s "linePass" (x,d,l,t.map) a ∧
      LinePassModel x d l t.map a ∧ phase = 0 ∧ lap = 0
  | .climb t d => Call w.gates e s "altitudePass" (alt,t,d) a ∧
      (a = 1 ↔ (t = 0 ∧ 2000000 < d.toNat) ∨ (t ≠ 0 ∧ alt ≠ 0 ∧ t.toNat ≤ alt.toNat+50)) ∧
      phase = 0 ∧ lap = 0
  | .intercept t n b x _ => ∃ g l, Plan w e s t g l ∧
      Call w.gates e s "interceptPass" (n,b,g,x,l,t.sine) a ∧
      (a = 1 ↔ InterceptModel n b g x l t.sine) ∧ phase = 0 ∧ lap = 0
  | .manual => a = 0 ∧ phase = 0 ∧ lap = 0
  | .arc t x d => ∃ g l, Plan w e s t g l ∧ Call w.gates e s "arcPass" (x,d,l,t.map) a ∧
      ArcPassModel x d l t.map a ∧ phase = 0 ∧ lap = 0
  | .hold term start out lead along range target _ =>
      ∃ (g : Cursor) (rule : UInt64),
        Call w.gates e s "holdGates" (start,out,lead,along,range) g ∧
        GatesModel start out lead along range g ∧
        Call w.control e s "holdRule" (term,mode) rule ∧
        Call w.approach e s "holdStep" (old.1,old.2.1,g.1,g.2.1,g.2.2,rule,alt,target) (phase,lap,a) ∧
        (term = 22 → mode = 1 → a ≠ 1)

-- An altitude, hold, intercept or manual leg is never the missed point.
-- The sign of the unrounded along-track or angular remainder is decisive.
def Crossed : Observation → Prop
  | .fix t x _ => t.map = 1 ∧ x.toNat ≤ 400000000000000
  | .arc t x _ => t.map = 1 ∧ x.toNat ≤ 360000
  | _ => False

theorem dispatch {w : Files} (c : Contracts w) (e : HostEnv Unit) (s : Store Unit)
    (old : Cursor) (m h : UInt64) (hh : h.toNat ≤ 200000) (obs : Observation) :
    ∃ a p l, Dispatch w e s old m h obs a p l ∧ (a = 3 ↔ Crossed obs) := by
  cases obs with
  | fix t x d =>
    obtain ⟨g,y,hp,bd⟩ := plan c e s t
    obtain ⟨a,call,spec⟩ := c.gates.straight e s x d y t.map bd
    exact ⟨a,0,0,⟨g,y,hp,call,spec,rfl,rfl⟩,spec.1⟩
  | climb t d =>
    refine ⟨altitudePass h t d,0,0,⟨c.gateAPI.altitudePass.call e s (h,t,d),
      altitude_pass_spec h t d hh,rfl,rfl⟩,?_⟩
    simp only [altitudePass,Crossed]
    split <;> split <;> decide
  | intercept t n b x hx =>
    obtain ⟨g,y,hp,bd⟩ := plan c e s t
    refine ⟨interceptPass n b g x y t.sine,0,0,⟨g,y,hp,
      c.gateAPI.interceptPass.call e s (n,b,g,x,y,t.sine),
      intercept_pass_spec n b g x y t.sine hx bd t.hs,rfl,rfl⟩,?_⟩
    simp only [interceptPass,Crossed]
    split <;> split <;> decide
  | manual => exact ⟨0,0,0,⟨rfl,rfl,rfl⟩,by simp [Crossed]⟩
  | arc t x d =>
    obtain ⟨g,y,hp,_⟩ := plan c e s t
    obtain ⟨a,call,spec⟩ := c.gates.curve e s x d y t.map
    exact ⟨a,0,0,⟨g,y,hp,call,spec,rfl,rfl⟩,spec.1⟩
  | hold t start out lead along range target hl =>
    obtain ⟨g,gate,spec⟩ := c.gates.hold e s start out lead along range hl
    obtain ⟨r,rule,_,_,indef⟩ := c.control.hold e s t m
    let y := holdStep old.1 old.2.1 g.1 g.2.1 g.2.2 r h target
    refine ⟨y.2.2,y.1,y.2.1,⟨g,r,gate,spec,rule,
      c.approachAPI.holdStep.call e s (old.1,old.2.1,g.1,g.2.1,g.2.2,r,h,target),?_⟩,?_⟩
    · intro hm missed
      have done := (hold_spec old.1 old.2.1 g.1 g.2.1 g.2.2 r h target hh).2.2
      simp [y,indef hm missed] at done ⊢
      exact done
    · simp only [y,holdStep,Crossed]
      split <;> simp
      split <;> simp
      split <;> simp

-- Two regression families, quantified over all gate inputs. Even a
-- nonzero supplied turn estimate cannot anticipate a tangent handoff.
def Protected (w : Files) : Prop :=
  ∀ e s (t : Turn) (along range left dist : UInt64),
    400000000000000 < along.toNat → 360000 < left.toNat →
    (t.map = 1 ∨ t.flyOver = 1 ∨
      (t.kind = 4 ∧ t.radial.toNat < 360000 ∧
        t.exit.toNat = (t.radial.toNat + (if t.right = 1 then 90000 else 270000))%360000)) →
    ∃ g a b, Plan w e s t g 0 ∧
      Call w.gates e s "linePass" (along,range,(0 : UInt64),t.map) a ∧
      Call w.gates e s "arcPass" (left,dist,(0 : UInt64),t.map) b ∧
      (a = (0 : UInt64) ∨ a = (2 : UInt64)) ∧ b = (0 : UInt64)

theorem protected_gate {w : Files} (c : Contracts w) : Protected w := by
  intro e s t x d left dist hx hleft h
  obtain ⟨g,l,hp,bd⟩ := plan c e s t
  have zero : l = 0 := by
    obtain ⟨out,_,_,bearing,_,_,_,_,_,_,stop⟩ := hp
    apply stop
    rcases h with hm | ho | ⟨kind,known,tangent⟩
    · exact Or.inr (Or.inl hm)
    · exact Or.inl ho
    · exact Or.inr (Or.inr (UInt64.toNat_inj.mp ((bearing.1 kind known).trans tangent.symm)))
  subst l
  obtain ⟨a,ca,straight⟩ := c.gates.straight e s x d 0 t.map bd
  obtain ⟨b,cb,arc⟩ := c.gates.curve e s left dist 0 t.map
  refine ⟨g,a,b,hp,ca,cb,?_,?_⟩
  · simp only [LinePassModel,UInt64.reduceToNat] at straight
    grind
  · simp only [ArcPassModel,UInt64.reduceToNat] at arc
    grind

-- A selected row supplies both the steering inputs and the altitude
-- inputs. A caller may vary these by phase (e.g. an inbound hold).
structure View where
  kind : UInt64
  term : UInt64
  course : UInt64
  direct : UInt64
  inbound : UInt64
  outbound : UInt64
  floor : UInt64
  following : UInt64
  floors : List UInt64
  inferred : UInt64

structure Frame where
  count : UInt64
  first : UInt64
  faf : UInt64
  map : UInt64
  altitude : UInt64
  minimum : UInt64
  prior : UInt64
  hc : count.toNat ≤ 64
  ha : altitude.toNat ≤ 200000
  hm : minimum.toNat ≤ 200000
  observe : UInt64 → Cursor → Observation
  row : UInt64 → UInt64 → View

structure Output where
  state : Cursor
  memory : Cursor
  flags : Cursor
  course : UInt64
  target : UInt64

def Published (w : Files) (e : HostEnv Unit) (s : Store Unit) (f : Frame)
    (a : UInt64) (o : Output) : Prop :=
  let i := o.state.1
  let m := o.state.2.1
  let p := o.memory.1
  let row := f.row i p
  ∃ high floor : UInt64,
    Call w.display e s "modeFlags" (i,f.faf,f.map,m,a,p) o.flags ∧
    FlagsModel i f.faf f.map m a p o.flags ∧
    Call w.display e s "steering" (row.kind,p,a,row.course,row.direct,row.inbound,row.outbound) o.course ∧
    (row.kind = 5 → (p = 0 → o.course = row.direct) ∧ (p = 1 → o.course = row.outbound) ∧
      (p = 2 → o.course = row.inbound)) ∧
    Readout.MaxCalls w.display e s row.floors high ∧ GreatestFloor row.floors high ∧
    Call w.display e s "turnFloor" (row.kind,row.term,p,row.floor,row.following) floor ∧
    Call w.approach e s "approachTarget" (m,o.flags.1,floor,f.minimum,high,row.inferred,f.prior) o.target ∧
    (m = 1 → o.target = if high = 0 then f.prior else high) ∧
    (m ≠ 1 → o.flags.1 = 1 → o.target.toNat = max floor.toNat f.minimum.toNat)

theorem publish {w : Files} (c : Contracts w) (e : HostEnv Unit) (s : Store Unit)
    (f : Frame) (a : UInt64) (state mem : Cursor) :
    ∃ o, o.state = state ∧ o.memory = mem ∧ Published w e s f a o := by
  let r := f.row state.1 mem.1
  obtain ⟨flags,cf,rule⟩ := c.display.flags e s state.1 f.faf f.map state.2.1 a mem.1
  obtain ⟨course,cs,steer,_⟩ :=
    c.display.course e s r.kind mem.1 a r.course r.direct r.inbound r.outbound
  obtain ⟨high,scan,highest⟩ := c.display.highest e s r.floors
  obtain ⟨floor,fl,_⟩ := c.display.floor e s r.kind r.term mem.1 r.floor r.following
  obtain ⟨target,ct,miss,fin,_⟩ :=
    c.approach.target e s state.2.1 flags.1 floor f.minimum high r.inferred f.prior
  exact ⟨⟨state,mem,flags,course,target⟩,rfl,rfl,high,floor,cf,rule,cs,steer,scan,highest,fl,ct,miss,fin⟩

def crossAction (a m go : UInt64) : UInt64 :=
  if a = 3 ∧ m ≠ 1 ∧ go = 1 then 1 else 0

-- The only automatic change from approach to missed mode is a marked
-- crossing with an altitude trigger. Commands are handled before this.
def Automatic (obs : Observation) (m last low h minimum after : UInt64) : Prop :=
  m ≠ 1 → (after = 1 ↔ last ≠ 1 ∧ Crossed obs ∧ h ≠ 0 ∧
    ((low ≠ 0 ∧ low.toNat + 150 ≤ h.toNat) ∨
      (minimum ≠ 0 ∧ minimum.toNat + 100 < h.toNat)))

theorem automatic {obs : Observation} {i n first m last low h minimum a : UInt64}
    {y t : Cursor} (gate : a = 3 ↔ Crossed obs)
    (cross : Missed m (if a = 3 then 1 else 0) low h minimum y)
    (move : Moves i n first m last a (crossAction a m y.1) t) :
    Automatic obs m last low h minimum t.2.1 := by
  intro active
  by_cases ended : last = 1
  · simp [move.1 ended,ended,active]
  have mode : t.2.1 = 1 ↔ crossAction a m y.1 = 1 := by
    by_cases go : crossAction a m y.1 = 1
    · simp [go,move.2.1 ended go]
    · simp [go,(move.2.2.1 ended go).2.1,active]
  rw [mode]
  by_cases past : a = 3
  · simp [crossAction,active,ended,past,gate.mp past,cross.1]
    grind
  · simp [crossAction,past,mt gate.mpr past]

-- At each successive cursor the input observation is recomputed with
-- reset memory. Fuel zero cannot produce guidance. The final ordinal
-- must be the same one used for all outputs.
def Walk (w : Files) (e : HostEnv Unit) (s : Store Unit) (f : Frame) :
    Nat → Cursor → Cursor → Output → Prop
  | 0, _, _, _ => False
  | budget+1, (i,m,last), old, o =>
    ∃ (a p l : UInt64) (mpt t : Cursor),
      Dispatch w e s old m f.altitude (f.observe i old) a p l ∧
      Call w.approach e s "missedPoint"
        (m,(if a = 3 then 1 else 0 : UInt64),old.2.2,f.altitude,f.minimum) mpt ∧
      Missed m (if a = 3 then 1 else 0) old.2.2 f.altitude f.minimum mpt ∧
      Call w.control e s "moveLeg" (i,f.count,f.first,m,last,a,crossAction a m mpt.1) t ∧
      Moves i f.count f.first m last a (crossAction a m mpt.1) t ∧
      Automatic (f.observe i old) m last old.2.2 f.altitude f.minimum t.2.1 ∧
      ((t.1 = i ∧ o.state = t ∧ o.memory = (p,l,mpt.2.2) ∧ Published w e s f a o) ∨
       (i.toNat < t.1.toNat ∧
        Call w.control e s "legMemory" ((1,p,l,mpt.2.2) : UInt64 × UInt64 × UInt64 × UInt64)
          ((0,0,0) : Cursor) ∧ Walk w e s f budget t (0,0,0) o))

theorem run {w : Files} (c : Contracts w) (e : HostEnv Unit) (s : Store Unit) (f : Frame)
    (budget : Nat) (state old : Cursor) (hi : state.1.toNat ≤ f.count.toNat)
    (room : f.count.toNat < state.1.toNat + budget) (hl : old.2.2.toNat ≤ 200000) :
    ∃ o, Walk w e s f budget state old o ∧
      state.1.toNat ≤ o.state.1.toNat ∧ o.state.1.toNat ≤ f.count.toNat := by
  induction budget generalizing state old with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨i,m,last⟩ := state
    change i.toNat ≤ f.count.toNat at hi
    change f.count.toNat < i.toNat + (fuel+1) at room
    obtain ⟨a,p,l,visit,gate⟩ := dispatch c e s old m f.altitude f.ha (f.observe i old)
    obtain ⟨y,cross,spec⟩ := c.approach.missed e s m (if a = 3 then 1 else 0)
      old.2.2 f.altitude f.minimum hl f.hm
    obtain ⟨t,step,rule⟩ := c.control.advance e s i f.count f.first m last a (crossAction a m y.1) hi f.hc
    have safe := automatic gate spec rule
    have bounds := rule.2.2.2
    by_cases stay : t.1 = i
    · obtain ⟨o,os,om,pub⟩ := publish c e s f a t (p,l,y.2.2)
      refine ⟨o,?_,?_⟩
      · rw [Walk]
        exact ⟨a,p,l,y,t,visit,cross,spec,step,rule,safe,Or.inl ⟨stay,os,om,pub⟩⟩
      · rw [os]; exact ⟨bounds.1,bounds.2.1⟩
    · have forward : i.toNat < t.1.toNat := by
        have lt := bounds.1
        have ne : t.1.toNat ≠ i.toNat := fun eq => stay (UInt64.toNat_inj.mp eq)
        omega
      obtain ⟨z,reset,hz,_⟩ := c.control.reset e s 1 p l y.2.2
      rw [hz rfl] at reset
      obtain ⟨o,walk,lo,high⟩ := ih t (0,0,0) bounds.2.1 (by omega) (by decide)
      refine ⟨o,?_,Nat.le_trans bounds.1 lo,high⟩
      rw [Walk]
      exact ⟨a,p,l,y,t,visit,cross,spec,step,rule,safe,Or.inr ⟨forward,reset,walk⟩⟩

-- End-to-end contract on the decoded files. The bound counts visits,
-- including the final, non-advancing one. The host provides the initial
-- cursor and per-visit geometry. Explicit commands run before this walk.
def Completion (w : Files) : Prop :=
  ∀ e s (f : Frame) (state old : Cursor),
    0 < state.1.toNat → state.1.toNat ≤ f.count.toNat → old.2.2.toNat ≤ 200000 →
    ∃ o, Walk w e s f (f.count.toNat + 1 - state.1.toNat) state old o ∧
      state.1.toNat ≤ o.state.1.toNat ∧ o.state.1.toNat ≤ f.count.toNat

-- A command either leaves the controller inactive or leads to a full
-- walk, with leg memory cleared exactly on entry. A vector command
-- supplies an already reconstructed procedure and selected ordinal.
def CommandFrame (w : Files) : Prop :=
  ∀ e s (f : Frame) (op request : UInt64) (prior old : Cursor), old.2.2.toNat ≤ 200000 →
    ∃ z, Call w.control e s "activate" (op,prior.1,f.count,request,f.first,prior.2.1) z ∧
      Activation op prior.1 f.count request f.first prior.2.1 z ∧
      (z.1 ≠ 0 → ∃ mem o,
        Call w.control e s "legMemory" (z.2.2,old.1,old.2.1,old.2.2) mem ∧
        (z.2.2 = 1 → mem = (0,0,0)) ∧ (z.2.2 ≠ 1 → mem = old) ∧
        Walk w e s f (f.count.toNat+1-z.1.toNat)
          (z.1,z.2.1,if z.2.2 = 1 then 0 else prior.2.2) mem o ∧
        z.1.toNat ≤ o.state.1.toNat ∧ o.state.1.toNat ≤ f.count.toNat)

theorem command_frame {w : Files} (c : Contracts w) : CommandFrame w := by
  intro e s f op request prior old hl
  obtain ⟨z,ca,model⟩ := c.control.command e s op prior.1 f.count request f.first prior.2.1
  refine ⟨z,ca,model,?_⟩
  intro _
  have hi : z.1.toNat ≤ f.count.toNat := model.2.2
  obtain ⟨mem,call,clear,same⟩ := c.control.reset e s z.2.2 old.1 old.2.1 old.2.2
  have low : mem.2.2.toNat ≤ 200000 := by
    by_cases h : z.2.2 = 1
    · rw [clear h]; decide
    · rw [same h]; exact hl
  have room : f.count.toNat < z.1.toNat + (f.count.toNat+1-z.1.toNat) := by omega
  obtain ⟨o,visits,bounds⟩ := run c e s f (f.count.toNat+1-z.1.toNat)
    (z.1,z.2.1,if z.2.2 = 1 then 0 else prior.2.2) mem hi room low
  exact ⟨mem,o,call,clear,same,visits,bounds⟩

theorem artifact : ∃ w : Files,
    Encoding.decode (binary_file% "../dist/junction.wasm") = .ok w.junction ∧
    Encoding.decode (binary_file% "../dist/turns.wasm") = .ok w.turns ∧
    Encoding.decode (binary_file% "../dist/passage.wasm") = .ok w.gates ∧
    Encoding.decode (binary_file% "../dist/approach.wasm") = .ok w.approach ∧
    Encoding.decode (binary_file% "../dist/stepper.wasm") = .ok w.control ∧
    Encoding.decode (binary_file% "../dist/readout.wasm") = .ok w.display ∧
    Contracts w ∧ Protected w ∧ CommandFrame w ∧ Completion w := by
  let w : Files := ⟨Junction.compiled.module,Turns.compiled.module,Passage.compiled.module,
    Approach.compiled.module,Stepper.compiled.module,Readout.compiled.module⟩
  have c : Contracts w :=
    ⟨(Junction.artifact.decoded _ Junction.artifact.roundTrip).2,
     (Turns.artifact.decoded _ Turns.artifact.roundTrip).2,
     (Passage.artifact.decoded _ Passage.artifact.roundTrip).2,
     (Approach.artifact.decoded _ Approach.artifact.roundTrip).2,
     (Stepper.artifact.decoded _ Stepper.artifact.roundTrip).2,
     (Readout.artifact.decoded _ Readout.artifact.roundTrip).2,
     (Passage.artifact.decoded _ Passage.artifact.roundTrip).1,
     (Approach.artifact.decoded _ Approach.artifact.roundTrip).1⟩
  refine ⟨w,Junction.artifact.roundTrip,Turns.artifact.roundTrip,Passage.artifact.roundTrip,
    Approach.artifact.roundTrip,Stepper.artifact.roundTrip,Readout.artifact.roundTrip,c,protected_gate c,command_frame c,?_⟩
  intro e s f state old _ hi hl
  exact run c e s f _ state old hi (by omega) hl

#print axioms artifact
open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.Flight
