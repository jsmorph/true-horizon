import rv32.glide.Watch
namespace GlideRV
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
open LeanExe.RV32

-- The Dwell proof uses the original LeanExe RV32 model. Relate the two
-- models at their public ABI, using only the clock, airport and event.
def Handoff (f : Frame) (q : Watch f) (s : State) :=
  Dwell.getR s 11 = f.now ∧ Dwell.getR s 12 = q.candidate.1 ∧ Dwell.getR s 13 = q.event.2

def Delivered (P : Platform) (σ : Nat → UInt32) (s : State)
    (now id event : W) :=
  ∃ u n t,
    Dwell.prepare P s (((Dwell.unpack Dwell.appBytes).take 13).mapM Dwell.decodeSetup) = some u ∧
    u.pc = Dwell.entry ∧ Dwell.read u.mem 0 = id ∧ Dwell.read u.mem 4 = now ∧
    Dwell.read u.mem 8 = event ∧
    run P σ (Dwell.fetch ((Dwell.unpack Dwell.appBytes).drop 13)) n u = some t ∧
    Dwell.Contract u.mem t ∧ Dwell.HistoryStep s.mem u.mem t.mem ∧ Dwell.Preserved u t ∧
    t.trace = s.trace ∧ t.reads = s.reads

theorem dispatch_image {P : Platform} {s : State} (σ : Nat → UInt32) {f : Frame}
    (q : Watch f) (entry : Dwell.Call P s) (wire : Handoff f q s) :
    WatchRule f q ∧ Delivered P σ s f.now (chosen f q.value.1.toNat q.sh q.shr)
      (fallback q.sh q.shr) := by
  have rule := watch_image q
  have event := rule.2.2.2.1
  have id := rule.2.2.2.2
  obtain ⟨u,n,t,prep,pc,_,args,ran,post',hist,frame,tr,rd⟩ :=
    Dwell.exact_image.2.2.2.2 P σ s entry
  exact ⟨rule,u,n,t,prep,pc,args.1.trans (wire.2.1.trans id),args.2.1.trans wire.1,
    args.2.2.1.trans (wire.2.2.trans event),ran,post',hist,frame,tr,rd⟩
end GlideRV
