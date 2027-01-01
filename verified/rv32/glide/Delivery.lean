import rv32.glide.Notify
import rv32.glide.Interpret
open P4
namespace GlideRV.Bridge
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def platform (p : Platform) : LeanExe.RV32.Platform := ⟨p.normal,p.device⟩
def convert (s : State) : LeanExe.RV32.State :=
  ⟨s.regs,s.pc,s.mem,s.trace.map (fun
    | .read a v => .read a v
    | .write a v => .write a v),s.reads⟩

-- All these conditions concern memory and layout at controller entry.
-- No precondition on any register produced by the controller.
def nextSP (s : State) : W := regs s 2 + 4294967264
structure Storage (c : Context) : Prop where
  age : (Dwell.read c.entry.mem 20).toNat < 5000
  separate : ∀ a : W, Dwell.Slot Dwell.B a → ∀ k : W, k < 4 →
    ∀ i, i < c.size → ¬ (a+k)-c.slot i < 4
  state : ∀ addr, Dwell.Slot Dwell.B addr → c.p.device addr = false ∧ c.p.mapped addr 4 = true
  stack : 16 ≤ (nextSP c.entry).toNat ∧
    ((nextSP c.entry).toNat ≤ Dwell.B.toNat ∨ Dwell.B.toNat+8216 ≤ (nextSP c.entry).toNat-16)
  saveFP : Dwell.Writable (platform c.p) (nextSP c.entry-16+8)
  saveRA : Dwell.Writable (platform c.p) (nextSP c.entry-16+12)

private theorem narrow (x : W) (h : x.toNat ≤ 65535) : (x <<< 16) >>> 16 = x := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight,UInt32.toNat_shiftLeft]
  simp only [UInt32.reduceToNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  change x.toNat*65536%4294967296/65536 = x.toNat
  omega

private theorem narrowEvent (x : W) (h : x.toNat ≤ 2) : x &&& 255 = x := by
  have sets : x = 0 ∨ x = 1 ∨ x = 2 := by
    simp only [← UInt32.toNat_inj,UInt32.reduceToNat]
    omega
  rcases sets with h|h|h <;> rw [h] <;> decide

theorem handoff_image {c : Context} {n t} {r : Record c.input}
    (h : Reached c n r t) (v : Valid c.input) (storage : Storage c)
    (a : Interpretation c.input r) :
    Dwell.Call (platform c.p) (convert t) ∧ Handoff a.f a.q (convert t) := by
  obtain ⟨_,_,_,event,choice⟩ := watch_image a.q
  have airport : a.q.candidate.1.toNat ≤ 65535 := by
    rw [choice]; unfold chosen; split
    · rw [a.airport];exact v.airport
    · decide
  have fallbackBound : a.q.event.2.toNat ≤ 2 := by
    rw [event]; unfold fallback; split
    · decide
    · split <;> decide
  have id : Dwell.getR (convert t) 12 = a.q.candidate.1 := by
    change regs t 12 = _
    rw [h.candidate,←a.candidate,narrow _ airport]
  have ev : Dwell.getR (convert t) 13 = a.q.event.2 := by
    change regs t 13 = _
    rw [h.event,←a.event,narrowEvent _ fallbackBound]
  have sp : Dwell.getR (convert t) 2 = nextSP c.entry := h.sp
  have esp : Dwell.sp (convert t) = nextSP c.entry - 16 := by
    rw [Dwell.sp,sp,UInt32.sub_eq_add_neg]
  refine ⟨⟨h.dispatch,by rw [id];exact airport,by rw [ev];exact fallbackBound,?_,storage.state,
    by rw [sp];exact storage.stack,by rw [esp];exact storage.saveFP,
    by rw [esp];exact storage.saveRA⟩,h.now.trans a.now.symm,id,ev⟩
  have eq (k : W) (hk : k < 4) :=
    h.outside (Dwell.B+20+k) (storage.separate _ (by unfold Dwell.Slot; decide +kernel) k hk)
  have z := eq 0 (by decide)
  rw [UInt32.add_zero] at z
  change (load32 t.mem (Dwell.B+20)).toNat < 5000
  unfold load32
  rw [z,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]
  exact storage.age

-- The conclusion retains the exact raw state, not only the abstract event.
theorem delivery_image (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (inc : Installed code) (entry : s.pc = address)
    (layout : Layout (context p σ code s)) (storage : Storage (context p σ code s))
    (v : Valid (context p σ code s).input) :
    let c := context p σ code s
    ∃ (r : Record c.input) (t : State) (a : Interpretation c.input r),
      Reached c steps r t ∧ Ready (fun j => load32 t.mem (c.slot j)) ∧
      MarginAt (c.input 1) a.f.margin ∧ WatchRule a.f a.q ∧
      Delivered (platform p) σ (convert t) (c.input 0)
        (chosen a.f a.q.value.1.toNat a.q.sh a.q.shr) (fallback a.q.sh a.q.shr) := by
  obtain ⟨r,t,h⟩ := notify_image p σ code s inc entry layout
  let a := r.interpret v
  obtain ⟨call,wire⟩ := handoff_image h v storage a
  obtain ⟨q,d⟩ := dispatch_image σ a.q call wire
  rw [a.now] at d
  exact ⟨r,t,a,h,next_ready h v,by rw [a.margin];exact (levels_image (r.levels v)).1,q,d⟩

end GlideRV.Bridge
