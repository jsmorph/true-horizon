import rv32.glide.NotifySpec
import rv32.glide.Dispatch
namespace GlideRV.Bridge
open GlideRV.Stream
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

structure Ready (i : Regs) : Prop where
  last : (i 6).toNat ≤ 4800000
  smooth : (i 7).toNat ≤ 4800000
  trend : (i 8).toNat ≤ 131072
  cold : i 6 = 0 → i 8 = 65536
  short : (i 9).toNat < 4
  shrink : (i 11).toNat < 4

structure Valid (i : Regs) : Prop extends Ready i where
  low : 1800000125 ≤ (i 1).toNat
  high : (i 1).toNat ≤ 2400000000
  airport : (i 2).toNat ≤ 65535
  seconds : (i 4).toNat ≤ 240

theorem bits (p : Pair) (h : p.1.toNat < 4 ∨ p.1 = 6) :
    (p.1 >>> 1) &&& 1 = active p ∧ p.1 &&& 6 = signal p ∧ (p.1 &&& 3).toNat < 4 := by
  have set : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 ∨ p.1 = 6 := by
    simp only [← UInt32.toNat_inj,UInt32.reduceToNat] at h ⊢
    omega
  simp only [active,signal]
  rcases set with h|h|h|h|h <;> rw [h] <;> decide

variable {i : Regs}

theorem Record.levels (r : Record i) (v : Valid i) : LevelCall (i 1) r.level.1 :=
  ⟨by have := v.low; omega,v.high,_,r.init,rfl⟩

theorem Record.pace (r : Record i) :
    r.timing.1.toNat = (if i 6 = 0 then 3000 else max 200 (min (age (i 0) (i 5)) 5000)) ∧
    r.timing.2 = (if i 6 = 0 then r.level.1 else i 6) := by
  obtain ⟨x,h,args⟩ := r.clock
  simp at args
  have eq := post pace_file.2.2 h
  simpa only [PaceRule,args] using eq

def Record.prior (r : Record i) (v : Valid i) : Previous :=
  ⟨i 7,r.timing.2,i 8,r.timing.1,v.smooth,by
    rw [r.pace.2]; split
    · exact (levels_image (r.levels v)).2.1
    · exact v.last,v.trend,by rw [r.pace.1];split <;> omega⟩

theorem Record.initial (r : Record i) (v : Valid i) (h : i 6 = 0) :
    r.value = (r.level.1,65536) := by
  have eq := (update_image (prev := some (r.prior v)) (m := r.level.1) (y := r.value)
    r.filter (levels_image (r.levels v)).2.1).1
  simp only [filtered,prior,r.pace.1,r.pace.2,h,v.cold h,↓reduceIte,UInt32.reduceToNat,
    smoothValue,trendValue,Nat.reduceSub,show min 3000 3000 = (3000 : Nat) from rfl,Nat.mul_zero,Prod.mk.injEq] at eq
  apply Prod.ext <;> simp only [← UInt32.toNat_inj,UInt32.reduceToNat] <;> split at eq <;> omega

structure Interpretation (i : Regs) (r : Record i) where
  f : Frame
  q : Watch f
  now : f.now = i 0
  margin : f.margin = r.level.1
  airport : f.airport = i 2
  other : f.other = i 3
  seconds : f.seconds = i 4
  short : f.short = (i 9,i 10)
  shrink : f.shrink = (i 11,i 12)
  previous : ∀ v : Valid i, f.prev = some (r.prior v)
  value : q.value = r.value
  sh : q.sh = r.sh
  shr : q.shr = r.shr
  candidate : q.candidate = r.airport
  event : q.event = r.event
  limits : (r.sh.1 &&& 3).toNat < 4 ∧ (r.shr.1 &&& 3).toNat < 4

def Record.interpret (r : Record i) (v : Valid i) : Interpretation i r := by
  have hm := (levels_image (r.levels v)).2.1
  have fil : Update (some (r.prior v)) r.level.1 r.value := r.filter
  obtain ⟨_,hb,ht⟩ := update_image fil hm
  have gg : r.gates = (flag (r.value.1.toNat ≥ 1600000),flag (r.value.1.toNat ≥ 1603200)) := by
    obtain ⟨x,h,args⟩ := r.threshold
    simp at args
    have eq := post thresholds_file.2.2 h
    simpa [ThresholdsRule,args] using eq
  have sh := r.short
  have inv : 1-r.gates.1 = flag (r.gates.1 = 0) := by
    rw [gg]
    by_cases e : r.value.1.toNat ≥ 1600000 <;> simp [flag,e]
  rw [inv] at sh
  obtain ⟨act,sig,bound⟩ := bits _ (latch_image (p := (i 9,i 10)) sh v.short (single _)
    (by rw [gg];exact single _)).2
  have proj := r.project
  rw [act] at proj
  have pe : r.flags = forecast r.value.1.toNat r.value.2.toNat (i 4).toNat r.sh := by
    obtain ⟨x,h,args⟩ := proj
    simp at args
    have eq := post projection_file.2.2 h
    simp only [ProjectionRule,args] at eq
    exact eq hb ht v.seconds (single _)
  obtain ⟨_,sig',bound'⟩ := bits _ (latch_image (p := (i 11,i 12)) r.shrink v.shrink
    (by rw [pe];exact single _) (by rw [pe];exact single _)).2
  have alert := r.choose
  rw [sig,sig'] at alert
  have hi : r.rebase.2.toNat ≤ 2400000000 := by
    obtain ⟨x,h,args⟩ := r.convert
    simp at args
    have eq := post levels_file.2.2 h
    simp only [LevelsRule,args] at eq
    rw [(eq (by decide) (by decide) hb).2.2.2]
    omega
  let f : Frame := ⟨some (r.prior v),r.level.1,i 0,i 4,(i 9,i 10),(i 11,i 12),
    i 2,i 3,r.rebase.2,hm,v.seconds,v.short,v.shrink,hi⟩
  let q : Watch f := ⟨r.value,r.gates,r.sh,r.flags,r.shr,r.event,r.airport,
    fil,r.threshold,sh,proj,r.shrink,alert,r.rebase,r.convert,rfl,r.eligible⟩
  exact ⟨f,q,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl,rfl,bound,bound'⟩

theorem next_ready {c : Context} {r : Record c.input} {n t}
    (h : Reached c n r t) (v : Valid c.input) :
    Ready (fun j => P4.load32 t.mem (c.slot j)) := by
  have saved := h.saved
  change [_,_,_,_,_,_,_,_,_,_,_,_,_] = _ at saved
  simp only [updated,List.cons.injEq] at saved
  obtain ⟨_,_,_,_,_,_,a,b,d,e,_,g,_⟩ := saved
  obtain ⟨m,hm,_⟩ := levels_image (r.levels v)
  obtain ⟨_,hs,ht⟩ := update_image (prev := some (r.prior v)) (m := r.level.1)
    (y := r.value) r.filter hm
  have hl := v.low
  unfold MarginAt at m
  have u := (r.interpret v).limits
  constructor <;> simp only [a,b,d,e,g] <;> first | assumption | (intro h; simp only [← UInt32.toNat_inj,UInt32.reduceToNat] at h;omega) | omega
end GlideRV.Bridge
