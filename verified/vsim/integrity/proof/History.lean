import vsim.integrity.proof.Clock

open P4 GlideRV
namespace VSIM.Integrity
abbrev Axis := Fin 3
abbrev Capture := Axis → Time

structure Frame where
  seq : W
  t : Time
  code : Axis → W

def capture (x : Words) : Capture := fun i => current x i
def frame (x : Words) : Frame := ⟨x 30,current x 0,fun i => raw x i⟩
def last (rs : List Frame) : Frame := rs.headD ⟨0,⟨0,0⟩,fun _ => 0⟩

-- A reverse chronological, unbounded reference history. Only genuine
-- increasing sequence numbers enter frames. A replay breaks qualification
-- but cannot hide a repeated code by resetting its comparison count.
structure Log where
  binding : W
  stopped : Bool
  times : List Capture
  frames : List Frame
  run : List Frame

def late (r : Frame) (rs : List Frame) :=
  (last rs).seq != 0 && decide ((last rs).t.us + 50000 < r.t.us)
def follows (r : Frame) (rs : List Frame) :=
  (last rs).seq != 0 && decide (r.seq.toNat = (last rs).seq.toNat + 1) && !late r rs

def equalTail (i : Axis) : List Frame → Nat
  | [] => 0
  | r :: rs =>
    if follows r rs && r.code i == (last rs).code i then equalTail i rs + 1 else 0

def rail (r : Frame) (i : Axis) := r.code i == 0 || r.code i == 65535
def suspect (r : Frame) (rs : List Frame) (i : Axis) :=
  decide (100 ≤ equalTail i (r :: rs))

namespace Log
def start (b : W) : Log := ⟨b,b == 0,[],[],[]⟩
def prev (h : Log) : Capture := h.times.headD (fun _ => ⟨0,0⟩)
def span (a b : Time) := decide (a.us < b.us) && decide (b.us ≤ a.us + 1000000)

def clocks (h : Log) (c : Capture) :=
  let d (i : Axis) := (c i).us - (h.prev i).us
  h.times.isEmpty ||
    (span (h.prev 0) (c 0) && span (h.prev 1) (c 1) && span (h.prev 2) (c 2) &&
     !drift (d 0) (d 1) && !drift (d 0) (d 2) && !drift (d 1) (d 2))

-- All x-dependence here and in advance is on the submitted event (21..33).
def accept (h : Log) (x : Words) :=
  !h.stopped && !(h.binding == 0 || !(x 21 == h.binding) || !(sample x || tick x) ||
    (sample x && x 30 == 0)) && !malformed x && x 23 == 1 && h.clocks (capture x)
def newer (h : Log) (x : Words) :=
  h.accept x && sample x && decide ((last h.frames).seq.toNat < (frame x).seq.toNat)
def good (h : Log) (x : Words) :=
  let r := frame x
  h.newer x && !(rail r 0 || rail r 1 || rail r 2 ||
    suspect r h.frames 0 || suspect r h.frames 1 || suspect r h.frames 2)
def keep (h : Log) (x : Words) := h.accept x && tick x && !late (frame x) h.frames

def advance (h : Log) (x : Words) : Log :=
  let r := frame x
  ⟨h.binding, !h.accept x,
   if h.accept x then capture x :: h.times else h.times,
   if h.newer x then r :: h.frames else h.frames,
   if h.keep x then h.run
   else if h.good x then r :: (if follows r h.frames then h.run else [])
   else []⟩

def replayLog (binding : W) (xs : List Words) : Log := xs.foldl advance (start binding)
end Log

-- State representation. Counts are compared against the full suffix of
-- consecutive, timely frames. Qualification is the length of the clean run.
structure Models (x : Words) (h : Log) : Prop where
  status : x 0 = flag (decide (2 ≤ h.run.length))
  session : x 2 = h.binding
  frozen : x 3 = flag h.stopped
  clocks : x 4 = flag (!h.times.isEmpty)
  priorTime : ∀ i : Axis, previous x i = h.prev i
  seq : x 11 = (last h.frames).seq
  time : lastTime x = (last h.frames).t
  value : ∀ i : Axis, lastRaw x i = (last h.frames).code i
  repeats : ∀ i : Axis, (counter x i).toNat = min 100 (equalTail i h.frames)
  started : x 20 = flag (decide (1 ≤ h.run.length))
end VSIM.Integrity
