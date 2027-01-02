import rv32.glide.SpanCPU
open P4
namespace GlideRV.Bridge.Glue.Flow.Span
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

-- One optional invariant at each instruction boundary. A5 is a known
-- address only where needed to justify a counter store.
def expected (pc : W) : Option W :=
  if pc == 0x401041dc then some 0x4ff27000
  else if (0x401041e0 ≤ pc && pc ≤ 0x4010424a) ||
          (0x40104750 ≤ pc && pc ≤ 0x4010477c) ||
          (0x40104948 ≤ pc && pc ≤ 0x40104952) ||
          (0x4010495e ≤ pc && pc ≤ 0x40104964) then some counterBase
  else none

def predict (known : Option W) : Expr → Option W
  | .inc a k => if a == 0 then some k else if a == 15 then known.map (·+k) else none
  | _ => none

def after (known : Option W) : Action → Option W
  | .assign d x => if d == 15 then predict known x else known
  | .call _ => none
  | _ => known

def permitted (known : Option W) : Action → Bool
  | .assign d _ => dead d.val
  | .put _ a k n =>
      if a == 27 then allowed (.panel k n)
      else if a == 2 then allowed (.stack k n)
      else a == 15 && known == some counterBase && allowed (.stats k n)
  | .call dest => allowed (.external dest)
  | _ => true

abbrev Rows := List (W × W)

def edgeOK (tail : Rows) (out : Option W) (d : W) :=
  (d == stop || tail.any (fun row => row.1 == d)) &&
  (expected d == none || expected d == out)

def successors (tail : Rows) (out : Option W) (next : W) : Action → Bool
  | .branch _ _ _ d => edgeOK tail out next && edgeOK tail out d
  | .jump d => edgeOK tail out d
  | _ => edgeOK tail out next

def check : Rows → Bool
  | [] => true
  | (pc,w)::rest =>
    match parse pc w with
    | none => false
    | some i =>
      pc != stop && permitted (expected pc) i &&
      successors rest (after (expected pc) i) (pc+width w) i && check rest

-- Every fallthrough, taken branch, compressed jump and modeled return
-- must lead strictly forward in this order or to the first time instruction.
theorem linked : raw.isSome = true ∧ words.length = 153 ∧
    (words.head?.map Prod.fst) = some start ∧ check words = true := by
  decide +kernel

end GlideRV.Bridge.Glue.Flow.Span
