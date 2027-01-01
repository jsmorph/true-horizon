import rv32.glide.Bridge

open P4
namespace GlideRV.Bridge

def context (p : Platform) (σ : Nat → W) (code : Code) (s : State) : Context :=
  ⟨p,σ,code,s,11,13,8⟩

-- Independent specification of the dataflow. The caller must exhibit
-- all ten invocations, in addition to a single run to dispatch.
structure Record (i : Regs) where
  level : Pair
  timing : Pair
  value : Pair
  gates : Pair
  sh : Pair
  flags : Pair
  shr : Pair
  event : Pair
  rebase : Pair
  airport : Pair
  init : On pc_levels app_levels levels [i 1,0] level
  clock : On pc_pace app_pace pace [i 0,i 5,i 6,level.1] timing
  filter : On pc_filterStep app_filterStep filterStep [i 7,timing.2,i 8,level.1,timing.1] value
  threshold : On pc_thresholds app_thresholds thresholds [value.1,1] gates
  short : On pc_hold app_hold hold [i 9,1-gates.1,gates.2,3000,10000,i 10,i 0] sh
  project : On pc_projection app_projection projection
    [value.1,value.2,i 4,(sh.1 >>> 1) &&& 1] flags
  shrink : On pc_hold app_hold hold [i 11,flags.1,flags.2,8000,20000,i 12,i 0] shr
  choose : On pc_alert app_alert alert [value.1,sh.1 &&& 6,shr.1 &&& 6] event
  convert : On pc_levels app_levels levels [2000000000,value.1] rebase
  eligible : On pc_eligible app_eligible GlideRV.eligible [i 2,i 3,rebase.2,event.1] airport

def updated (i : Regs) (a : Record i) : List W :=
  [i 0,i 1,i 2,i 3,i 4,i 0,a.level.1,a.value.1,a.value.2,
    a.sh.1 &&& 3,a.sh.2,a.shr.1 &&& 3,a.shr.2]

structure Reached (c : Context) (steps : Nat) (a : Record c.input) (t : State) : Prop where
  ran : run c.p c.σ c.code steps c.entry = some t
  dispatch : t.pc = Dwell.functionPC
  sp : regs t 2 = regs c.entry 2 + 4294967264
  panel : regs t 10 = regs c.entry 10
  now : regs t 11 = c.input 0
  candidate : regs t 12 = (a.airport.1 <<< 16) >>> 16
  event : regs t 13 = a.event.2 &&& 255
  saved : (List.range 13).map (fun i => load32 t.mem (c.slot i)) = updated c.input a
  outside : ∀ b : W, (∀ i, i < c.size → ¬ b-c.slot i < 4) → t.mem b = c.entry.mem b
  trace : t.trace = c.entry.trace
  reads : t.reads = c.entry.reads

end GlideRV.Bridge
