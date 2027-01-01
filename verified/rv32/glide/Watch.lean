import rv32.glide.Flight
import rv32.glide.Physical
namespace GlideRV
open GlideRV.Stream
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

structure Previous where
  smooth : W
  last : W
  trend : W
  dt : W
  valid : smooth.toNat ≤ 4800000 ∧ last.toNat ≤ 4800000 ∧ trend.toNat ≤ 131072 ∧
    200 ≤ dt.toNat ∧ dt.toNat ≤ 5000

def Update (prev : Option Previous) (m : W) (y : Pair) :=
  match prev with
  | none => y = (m,65536)
  | some p => On pc_filterStep app_filterStep filterStep [p.smooth,p.last,p.trend,m,p.dt] y

def filtered (prev : Option Previous) (m : W) : Row :=
  match prev with
  | none => (m.toNat,65536)
  | some p => (smoothValue p.smooth.toNat m.toNat (min p.dt.toNat 3000),
    trendValue p.last.toNat p.trend.toNat m.toNat p.dt.toNat)

theorem update_image {prev m y} (call : Update prev m y) (hm : m.toNat ≤ 4800000) :
    (y.1.toNat,y.2.toNat) = filtered prev m ∧ y.1.toNat ≤ 4800000 ∧ y.2.toNat ≤ 131072 := by
  cases prev with
  | none => simp [Update] at call;rw [call];exact ⟨rfl,hm,by simp⟩
  | some p =>
    obtain ⟨x,h,args⟩ := call
    simp at args
    have eq := post filterStep_file.2.2 h
    simp only [FilterStepRule,args] at eq
    obtain ⟨a,b,c,_,d⟩ := p.valid
    obtain ⟨f,g,rest⟩ := eq a b c hm d
    exact ⟨Prod.ext f g,rest⟩

def tick (p : Pair) (set clear up down now : W) : Pair :=
  let active := 2 ≤ p.1.toNat
  let want := if active then clear = 1 else set = 1
  let timeout := if active then down.toNat else up.toNat
  if ¬want then (if active then 2 else 0,p.2)
  else if p.1.toNat%2 = 0 then (if active then 3 else 1,now)
  else if age now p.2 < timeout then p
  else (if active then 0 else 6,p.2)

theorem latch_image {p : Pair} {set clear up down now y}
    (call : On pc_hold app_hold hold [p.1,set,clear,up,down,p.2,now] y)
    (hs : p.1.toNat < 4) (ha : set.toNat ≤ 1) (hb : clear.toNat ≤ 1) :
    y = tick p set clear up down now ∧ (y.1.toNat < 4 ∨ y.1 = 6) := by
  obtain ⟨x,h,args⟩ := call
  simp at args
  have eq := post hold_file.2.2 h
  simp only [HoldRule,args] at eq
  have e : y = tick p set clear up down now := eq hs ha hb
  refine ⟨e,?_⟩
  rw [e]
  simp only [tick]
  repeat' first | (solve | simp [hs]) | split

def active (p : Pair) := flag (2 ≤ p.1.toNat)
def signal (p : Pair) : W := if 3 < p.1.toNat then 6 else if 2 ≤ p.1.toNat then 2 else 0
def forecast (m t seconds : Nat) (sh : Pair) : Pair :=
  let f := 4*m+t*seconds
  let b := 6400000+65536*seconds
  (flag (m ≥ 1600000 ∧ t < 65472 ∧ active sh = 0 ∧ f < b),flag (f ≥ b+19200))
def fallback (sh shr : Pair) : W :=
  if 3 < sh.1.toNat then 2 else if 3 < shr.1.toNat then 1 else 0
def tight (m : Nat) (sh shr : Pair) :=
  flag (m < 1604800 ∨ 2 ≤ sh.1.toNat ∨ 2 ≤ shr.1.toNat)

theorem single (p : Prop) [Decidable p] : (flag p).toNat ≤ 1 := by
  unfold flag;split <;> decide

structure Frame where
  prev : Option Previous
  margin : W
  now : W
  seconds : W
  short : Pair
  shrink : Pair
  airport : W
  other : W
  current : W
  valid : margin.toNat ≤ 4800000 ∧ seconds.toNat ≤ 240 ∧ short.1.toNat < 4 ∧
    shrink.1.toNat < 4 ∧ current.toNat ≤ 2400000000

-- The returned timing bit is stored in Held. Only active and rising
-- bits are handed to the alert selector.
structure Watch (f : Frame) where
  value : Pair
  gates : Pair
  sh : Pair
  flags : Pair
  shr : Pair
  event : Pair
  candidate : Pair
  filteredCall : Update f.prev f.margin value
  thresholdCall : On pc_thresholds app_thresholds thresholds [value.1,1] gates
  shortCall : On pc_hold app_hold hold
    [f.short.1,flag (gates.1 = 0),gates.2,3000,10000,f.short.2,f.now] sh
  projectionCall : On pc_projection app_projection projection
    [value.1,value.2,f.seconds,active sh] flags
  shrinkCall : On pc_hold app_hold hold
    [f.shrink.1,flags.1,flags.2,8000,20000,f.shrink.2,f.now] shr
  alertCall : On pc_alert app_alert alert [value.1,signal sh,signal shr] event
  rebase : Pair
  rebaseCall : On pc_levels app_levels levels [2000000000,value.1] rebase
  currentWord : f.current = rebase.2
  eligibleCall : On pc_eligible app_eligible eligible [f.airport,f.other,f.current,event.1] candidate

theorem Watch.currentCode {f : Frame} (q : Watch f) :
    f.current.toNat = 1800000000+125*q.value.1.toNat := by
  obtain ⟨x,h,args⟩ := q.rebaseCall
  simp at args
  have calcEq := post levels_file.2.2 h
  simp only [LevelsRule,args] at calcEq
  rw [q.currentWord]
  exact (calcEq (by decide) (by decide) (update_image q.filteredCall f.valid.1).2.1).2.2.2

def chosen (f : Frame) (m : Nat) (sh shr : Pair) :=
  if f.other.toNat ≥ 2000000000 ∧ f.other.toNat ≥ 1800000000+125*m+1000000 ∧
    1800000000+125*m < 2200000001 ∧ tight m sh shr = 1 then f.airport else (65535 : W)

def WatchRule (f : Frame) (q : Watch f) :=
  let m := q.value.1.toNat
  let t := q.value.2.toNat
  let g := forecast m t f.seconds.toNat q.sh
  (m,t) = filtered f.prev f.margin ∧
  q.sh = tick f.short (flag (m < 1600000)) (flag (m ≥ 1603200)) 3000 10000 f.now ∧
  q.shr = tick f.shrink g.1 g.2 8000 20000 f.now ∧
  q.event.2 = fallback q.sh q.shr ∧ q.candidate.1 = chosen f m q.sh q.shr

theorem signal_spec (p : Pair) : (2 ≤ (signal p).toNat ↔ 2 ≤ p.1.toNat) ∧
    (3 < (signal p).toNat ↔ 3 < p.1.toNat) := by
  by_cases a : 3 < p.1.toNat <;> by_cases b : 2 ≤ p.1.toNat <;> simp [signal,a,b] <;> omega

theorem watch_image {f : Frame} (q : Watch f) : WatchRule f q := by
  obtain ⟨hm,hs,sh,shr,hc⟩ := f.valid
  obtain ⟨v,a,b⟩ := update_image q.filteredCall hm
  obtain ⟨x,h,args⟩ := q.thresholdCall
  simp at args
  have gg := post thresholds_file.2.2 h
  simp [ThresholdsRule,args] at gg
  have u := (latch_image (p := f.short) q.shortCall sh (single _) (by rw [gg];exact single _)).1
  rw [gg] at u
  have flip (m : Nat) : flag (flag (m ≥ 1600000) = 0) = flag (m < 1600000) := by
    by_cases h : m < 1600000 <;> simp [flag,h,Nat.not_le.mpr,show (m ≥ 1600000) ↔ ¬m < 1600000 by omega]
  rw [flip] at u
  obtain ⟨x',h',args'⟩ := q.projectionCall
  simp at args'
  have proj := post projection_file.2.2 h'
  simp only [ProjectionRule,args'] at proj
  have pe : q.flags = forecast q.value.1.toNat q.value.2.toNat f.seconds.toNat q.sh :=
    proj a b hs (single _)
  have z := (latch_image (p := f.shrink) q.shrinkCall shr
    (by rw [pe];exact single _) (by rw [pe];exact single _)).1
  rw [pe] at z
  obtain ⟨x'',h'',args''⟩ := q.alertCall
  simp at args''
  have event := post alert_file.2.2 h''
  simp only [AlertRule,args'',(signal_spec q.sh).1,(signal_spec q.shr).1,
    (signal_spec q.sh).2,(signal_spec q.shr).2] at event
  obtain ⟨r,hc',w⟩ := q.eligibleCall
  simp at w
  have el := post eligible_file.2.2 hc'
  simp only [EligibleRule,w] at el
  specialize el hc (by rw [event.1];exact single _)
  rw [q.currentCode,event.1] at el
  exact ⟨v,u,z,event.2,el⟩
end GlideRV
