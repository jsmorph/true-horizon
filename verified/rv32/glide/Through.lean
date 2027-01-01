import rv32.glide.Board
import rv32.glide.Delivery

/- Run the compiler-generated dispatch setup, the dwell branches and the
   watch controller in the same P4 machine and the same code memory. -/
open P4
namespace GlideRV.Bridge
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

def setupPC (n : Nat) := Board.functionPC + UInt32.ofNat (4*n)
def setupCode := fetch Board.functionPC (Dwell.appBytes.take 52)
def restCode := fetch Board.entry (Dwell.appBytes.drop 52)

theorem body_image : restCode = Board.code ∧ Board.B = Dwell.B ∧
    Board.functionPC = Dwell.functionPC ∧ Board.entry = setupPC 13 := by
  have h : Dwell.unpack (Dwell.appBytes.drop 52) = Board.words := by decide +kernel
  refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  unfold restCode fetch Board.code
  rw [h]

private theorem extend {p σ code part n s t} (inc : Includes part code)
    (h : run p σ part n s = some t) : run p σ code n s = some t := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [run] at h ⊢
    have same : step p σ code s = step p σ part s := by
      cases eq : part s.pc with
      | none => simp [step,eq] at h
      | some w => simp only [step,inc _ _ eq,eq]
    rw [same]
    cases e : step p σ part s <;> rw [e] at h
    · contradiction
    exact ih h

private def Through (p : Platform) (σ : Nat → W) (code : Code) (s : State) (n : Nat) (t : State) :=
  run p σ code n s = some t ∧ t.pc = setupPC n

variable {p : Platform} {σ : Nat → W} {code : Code} {s t : State} {n : Nat}

private theorem Through.next (h : Through p σ code s n t) (inc : Includes setupCode code)
    (op : Instr) (found : (setupCode (setupPC n)).bind decode = some op)
    (u : State) (e : exec p σ op t = some u) (pc : u.pc = t.pc+4) :
    Through p σ code s (n+1) u := by
  have decoded : (code t.pc).bind decode = some op := by
    rw [h.2]
    cases eq : setupCode (setupPC n) with
    | none => rw [eq] at found;contradiction
    | some w => rw [inc _ _ eq,←eq];exact found
  refine ⟨Stream.combine h.1 (m := 1) (by rw [run,one decoded,e];rfl),?_⟩
  rw [pc,h.2,setupPC,setupPC,Nat.mul_add,UInt32.ofNat_add,UInt32.add_assoc]
  rfl

private def move (s : State) (d : Fin 32) (v : W) := {s.setX d v with pc := s.pc+4}

private theorem Through.store (h : Through p σ code s n t) (inc : Includes setupCode code)
    (b a : Fin 32) (k : Fin 32)
    (found : (setupCode (setupPC n)).bind decode = some (.sw b a 0 k))
    (addr value : W) (base : t.x a + sext 12 k.val = addr) (val : t.x b = value)
    (ok : Board.Writable p addr) :
    Through p σ code s (n+1) {t with pc := t.pc+4, mem := store32 t.mem addr value} := by
  apply h.next inc _ found _ _ rfl
  simp only [exec,storeWord,show (0 : Fin 128).val * 32 + k.val = k.val from Nat.zero_add _,
    base,val,ok.1,ok.2.1,ok.2.2,ne_eq,not_true_eq_false,Bool.false_eq_true,↓reduceIte]
  rfl

private theorem Through.copy (h : Through p σ code s n t) (inc : Includes setupCode code)
    (d a : Fin 32) (found : (setupCode (setupPC n)).bind decode = some (.addi d a 0)) :
    Through p σ code s (n+1) (move t d (t.x a)) := by
  apply h.next inc _ found _ _ rfl
  simp only [exec,show sext 12 (0 : Fin 4096).val = 0 from rfl,UInt32.add_zero,move]

private theorem Through.addi (h : Through p σ code s n t) (inc : Includes setupCode code)
    (d a : Fin 32) (k : Fin 4096) (found : (setupCode (setupPC n)).bind decode = some (.addi d a k))
    (v : W) (eq : t.x a + sext 12 k.val = v) :
    Through p σ code s (n+1) (move t d v) := by
  apply h.next inc _ found _ _ rfl
  simp only [exec,eq,move]

-- Sign extension of the low immediate and rounding of the high part
-- are checked again for the current link address.
def upper := field 1048576 ((Board.B.toNat+2048)/4096)
def lower := field 4096 Board.B.toNat

private theorem relocation : Board.high + sext 12 lower.val = Board.B := by decide +kernel

theorem setup_image (σ : Nat → W) (call : Board.Call p s) (inc : Includes setupCode code) :
    ∃ u, run p σ code 13 s = some u ∧ u.pc = Board.entry ∧ u.x 5 = Board.B ∧
      u.mem = Board.passed s ∧ u.trace = s.trace ∧ u.reads = s.reads := by
  have h0 : Through p σ code s 0 s := ⟨rfl,call.pc⟩
  have h1 := h0.next inc (.addi 2 2 4080) (by decide +kernel) (move s 2 (Board.sp s)) rfl rfl
  have h2 := h1.next inc (.lui 5 upper) (by decide +kernel) (move (move s 2 (Board.sp s)) 5 Board.high) rfl rfl
  have h3 := h2.store inc 8 2 8 (by decide +kernel) (Board.sp s+8) (s.x 8) rfl rfl call.saveFP
  have h4 := h3.addi inc 14 5 lower (by decide +kernel) Board.B relocation
  have h5 := h4.store inc 1 2 12 (by decide +kernel) (Board.sp s+12) (s.x 1) rfl rfl call.saveRA
  have h6 := h5.copy inc 15 11 (by decide +kernel)
  have h7 := h6.copy inc 11 12 (by decide +kernel)
  have h8 := h7.copy inc 8 10 (by decide +kernel)
  have h9 := h8.copy inc 12 13 (by decide +kernel)
  have valid (k : W) (slot : Board.Slot Board.B (Board.B+k)) : Board.Writable p (Board.B+k) :=
    ⟨slot.1,call.state _ slot⟩
  have h10 := h9.store inc 11 14 0 (by decide +kernel) (Board.B+0) (s.x 12) rfl rfl
    (valid _ (by unfold Board.Slot; decide +kernel))
  have h11 := h10.store inc 15 14 4 (by decide +kernel) (Board.B+4) (s.x 11) rfl rfl
    (valid _ (by unfold Board.Slot; decide +kernel))
  have h12 := h11.store inc 13 14 8 (by decide +kernel) (Board.B+8) (s.x 13) rfl rfl
    (valid _ (by unfold Board.Slot; decide +kernel))
  have h13 := h12.addi inc 5 5 lower (by decide +kernel) Board.B relocation
  exact ⟨_,h13.1,h13.2,rfl,rfl,rfl,rfl⟩

structure Private (c : Context) : Prop where
  state : ∀ i, i < c.words → ∀ k : W, k < 4 →
    (c.slot i+k).toNat < Board.B.toNat ∨ Board.B.toNat+8216 ≤ (c.slot i+k).toNat
  stack : ∀ i, i < c.words → ∀ k : W, k < 4 →
    ¬ (c.slot i+k)-(nextSP c.entry-16+8) < 4 ∧ ¬ (c.slot i+k)-(nextSP c.entry-16+12) < 4

theorem dispatcher (σ : Nat → W) (call : Board.Call p s) (inc : Includes setupCode code)
    (body : Includes restCode code) :
    ∃ n t, run p σ code (13+n) s = some t ∧ Board.Contract (Board.passed s) t ∧
      t.trace = s.trace ∧ t.reads = s.reads := by
  obtain ⟨u,h,pc,ptr,mem,tr,rd⟩ := setup_image σ call inc
  have args := Board.arguments call
  have inputs : Board.Inputs u.mem := by
    unfold Board.Inputs
    rw [mem,args.1,args.2.2.1,args.2.2.2.2.2.1]
    exact ⟨call.raw,call.fallback,call.age⟩
  let c : Board.Context := ⟨p,σ,u,Board.B,ptr,call.state⟩
  obtain ⟨n,t,ran,contract,_,trace,reads⟩ := Board.dispatch_correct c rfl pc inputs
  rw [body_image.1] at body
  exact ⟨n,t,Stream.combine h (extend body ran),mem ▸ contract,trace.trans tr,reads.trans rd⟩

variable {c : Context} {r : Record c.input} {u : State}

private theorem before (h : Reached c n r u) (w : Storage c)
    (a : W) (ha : Board.Slot Board.B a) :
    load32 u.mem a = load32 c.entry.mem a := by
  have same (k : W) (hk : k < 4) := h.outside (a+k) (w.separate a ha k hk)
  have z := same 0 (by decide)
  rw [UInt32.add_zero] at z
  unfold load32
  rw [z,same 1 (by decide),same 2 (by decide),same 3 (by decide)]

private theorem after_frame (h : Reached c n r u) (w : Private c)
    (post : Board.Contract (Board.passed u) t) (j : Nat) (hj : j < c.words) :
    load32 t.mem (c.slot j) = load32 u.mem (c.slot j) := by
  have frame : Board.Frame (Board.passed u) t.mem := post.2.2.2.1.2.2.2.2.2.2.2.2.1
  have sp : Board.sp u = nextSP c.entry-16 := by
    rw [UInt32.sub_eq_add_neg];exact congrArg (· + (-16 : W)) h.sp
  have f (k : W) (hk : k < 4) : t.mem (c.slot j+k) = u.mem (c.slot j+k) := by
    have a := w.state j hj k hk
    have b := w.stack j hj k hk
    rw [frame _ a]
    have hdr (d v : W) (hd : Board.Header d) (m : Board.Mem) :
        Board.put m d v (c.slot j+k) = m (c.slot j+k) := Board.put_frame m d v _ hd a
    unfold Board.passed
    rw [hdr _ _ (by unfold Board.Header;decide),hdr _ _ (by unfold Board.Header;decide),
      hdr _ _ (by unfold Board.Header;decide)]
    simp only [Board.spill,sp,store32,b.2,b.1,↓reduceIte]
  have z := f 0 (by decide)
  rw [UInt32.add_zero] at z
  unfold load32
  rw [z,f 1 (by decide),f 2 (by decide),f 3 (by decide)]

structure Result (c : Context) (r : Record c.input) (a : Interpretation c.input r)
    (u t : State) (n : Nat) : Prop where
  first : Reached c steps r u
  ran : run c.p c.σ c.code (steps+13+n) c.entry = some t
  margin : MarginAt (c.input 1) a.f.margin
  watch : WatchRule a.f a.q
  cold : c.input 6 = 0 → a.q.value = (a.f.margin,65536)
  now : Board.read (Board.passed u) 4 = c.input 0
  id : Board.read (Board.passed u) 0 = chosen a.f a.q.value.1.toNat a.q.sh a.q.shr
  event : Board.read (Board.passed u) 8 = fallback a.q.sh a.q.shr
  priorClock : Board.read (Board.passed u) 12 = Board.read c.entry.mem 12
  decision : Board.Contract (Board.passed u) t
  history : Board.HistoryStep c.entry.mem (Board.passed u) t.mem
  saved : ∀ j, j < c.words → load32 t.mem (c.slot j) = load32 u.mem (c.slot j)
  ready : Ready (fun j => load32 t.mem (c.slot j))
  trace : t.trace = c.entry.trace
  reads : t.reads = c.entry.reads

-- One fetch function, one initial state. No hypothesis about intermediate
-- invocations, the watch, argument values, dispatcher state or termination.
theorem through_image (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (inc : Installed code) (setup : Includes setupCode code) (body : Includes restCode code)
    (entry : s.pc = address) (layout : Layout (context p σ code s))
    (storage : Storage (context p σ code s)) (privateRAM : Private (context p σ code s))
    (v : Valid (context p σ code s).input) :
    let c := context p σ code s
    ∃ (r : Record c.input) (a : Interpretation c.input r) (u t : State) (n : Nat),
      Result c r a u t n := by
  let c := context p σ code s
  obtain ⟨r,u,h⟩ := notify_image p σ code s inc entry layout
  let a := r.interpret v
  have q := watch_image a.q
  obtain ⟨d,wire⟩ := handoff_image h v storage a
  have call : Board.Call p u := ⟨d.pc,d.raw,d.fallback,d.age,d.state,d.stack,d.saveFP,d.saveRA⟩
  obtain ⟨n,t,ran,post,tr,rd⟩ := dispatcher σ call setup body
  obtain ⟨id,now,event,clock,pre,age,seen⟩ := Board.arguments call
  have frame := after_frame h privateRAM post
  have full : run p σ code (steps+13+n) s = some t := by
    rw [Nat.add_assoc];exact Stream.combine h.ran ran
  refine ⟨r,a,u,t,n,h,full,by rw [a.margin];exact (levels_image (r.levels v)).1,q,?_,
    now.trans h.now,id.trans (wire.2.1.trans q.2.2.2.2),event.trans (wire.2.2.trans q.2.2.2.1),
    clock.trans (before h storage _ (by unfold Board.Slot;decide +kernel)),post,?_,frame,?_,
    tr.trans h.trace,rd.trans h.reads⟩
  · intro z;rw [a.value,a.margin];exact r.initial v z
  · apply Board.history (s := s) post
    · exact pre.trans (before h storage _ (by unfold Board.Slot;decide +kernel))
    · exact age.trans (before h storage _ (by unfold Board.Slot;decide +kernel))
    · intro j hj
      rw [seen j hj]
      unfold Board.Seen
      rw [before h storage _ (Board.inside Board.fits hj)]
      rfl
  · have ready := next_ready h v
    have keep (j : Nat) (hj : j < 13) := frame j hj
    constructor <;> simp only [keep 6 (by decide),keep 7 (by decide),keep 8 (by decide),
      keep 9 (by decide),keep 11 (by decide)] <;> first
      | exact ready.last | exact ready.smooth | exact ready.trend
      | exact ready.cold | exact ready.short | exact ready.shrink

end GlideRV.Bridge
