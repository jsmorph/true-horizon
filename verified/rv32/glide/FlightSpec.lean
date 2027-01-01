import rv32.glide.Bridge

open P4
namespace GlideRV.Bridge.Aircraft

def context (p : Platform) (σ : Nat → W) (code : Code) (s : State) : Context :=
  ⟨p,σ,code,s,10,15,8⟩

-- Flight packet. Words 0..9 are raw binary32, word 10 selects full
-- initial speed. No lossy conversion on the way into the controller.
structure Record (i : Regs) where
  north : Pair
  east : Pair
  cos : Pair
  sin : Pair
  dot : Pair
  parts : Pair
  tas : Pair
  root : Pair
  ratio : Pair
  wind : Pair
  speed : Pair
  slower : Pair
  turn : Pair
  cost : Pair
  altitude : Pair
  start : Pair
  reserve : Pair
  permit : Pair
  nCall : On pc_nearest app_nearest nearest [i 0,10] north
  eCall : On pc_nearest app_nearest nearest [i 1,10] east
  cCall : On pc_nearest app_nearest nearest [i 2,10000] cos
  sCall : On pc_nearest app_nearest nearest [i 3,10000] sin
  dotCall : On pc_project app_project project [north.1,east.1,cos.1,sin.1] dot
  partsCall : On pc_resolve app_resolve resolve [dot.1,dot.2] parts
  tasCall : On pc_nearest app_nearest nearest [i 4,10] tas
  rootCall : On pc_forward app_forward forward [tas.1,parts.2] root
  ratioCall : On pc_nearest app_nearest nearest [i 5,100] ratio
  windCall : On pc_wind app_wind GlideRV.wind
    [tas.1,parts.2,root.1,parts.1 >>> 16,(parts.1 <<< 16) >>> 16,ratio.1] wind
  speedCall : On pc_quant app_quant quant [i 4,1,0] speed
  slowerCall : On pc_quant app_quant quant [i 9,1,0] slower
  turnCall : On pc_quant app_quant quant [i 8,1,0] turn
  costCall : On pc_costs app_costs costs
    [speed.2,(speed.2-slower.1)*i 10+slower.1,turn.2,ratio.1] cost
  altCall : On pc_quant app_quant quant [i 6,100,6553600] altitude
  startCall : On pc_start app_start GlideRV.start [altitude.1,cost.1,cost.2] start
  reserveCall : On pc_quant app_quant quant [i 7,1,0] reserve
  permitCall : On pc_permit app_permit GlideRV.permit [start.1,wind.1] permit

def updated (i : Regs) (a : Record i) : List W :=
  [i 0,i 1,i 2,i 3,i 4,i 5,i 6,i 7,i 8,i 9,i 10,
    a.start.1*a.permit.1,a.wind.1*a.permit.1,a.permit.1*a.wind.2,a.permit.1*a.reserve.2]

structure Returned (c : Context) (steps : Nat) (a : Record c.input) (t : State) : Prop where
  ran : run c.p c.σ c.code steps c.entry = some t
  pc : t.pc = c.entry.x 1
  stack : regs t 2 = regs c.entry 2
  preserved : ∀ j, j < 32 → caller j = false → regs t j = regs c.entry j
  saved : (List.range 15).map (fun i => load32 t.mem (c.slot i)) = updated c.input a
  outside : ∀ b : W, (∀ i, i < c.size → ¬ b-c.slot i < 4) → t.mem b = c.entry.mem b
  trace : t.trace = c.entry.trace
  reads : t.reads = c.entry.reads

end GlideRV.Bridge.Aircraft
