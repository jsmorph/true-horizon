import rv32.glide.Pins
import rv32.glide.Atomic
open P4 GlideRV.Channel
namespace GlideRV.Bridge.Glue
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000

-- Global data addresses in the recorded P4 link. These data and gp/base
-- assumptions must be reviewed when moving the code to a different layout.
def gp : W := 0x4ff24900
def middle : W := 0x4ff24308
def front : W := 0x4ff2430c
def sweeps : W := 0x4ff6ac5c
def current : W := 0x4ff6ac68
def back : W := 0x4ff6ac6c
def array : W := 0x4ff6ac70

variable {p : Platform} {σ : Nat → W} {code : Code} {s t : State}

def next (s : State) (d : Fin 32) (w : W) := {s.setX d w with pc := s.pc+4}
def store (s : State) (loc w : W) := {s with mem := store32 s.mem loc w, pc := s.pc+4}

theorem read32 {a d k loc} (found : (code s.pc).bind decode = some (.lw d a k))
    (eq : s.x a + sext 12 k.val = loc) (normal : Stream.Readable p loc) :
    Path p σ code s (next s d (load32 s.mem loc)) := by
  apply single
  rw [one found]
  simp [exec,loadWord,eq,normal.1,normal.2.1,normal.2.2,next]

theorem write32 {d a k l loc v} (found : (code s.pc).bind decode = some (.sw d a k l))
    (eq : s.x a + sext 12 (k.val*32+l.val) = loc) (value : s.x d = v)
    (normal : Stream.Readable p loc) : Path p σ code s (store s loc v) := by
  apply single
  rw [one found]
  simp [exec,storeWord,eq,value,normal.1,normal.2.1,normal.2.2,store]

theorem address32 (i : W) (h : i = 0x4ff6b000) : i + sext 12 (99*32+12) = back := by
  rw [h];rfl

def postSite (worker : Bool) := if worker then Worker.site else Local.site

theorem post_link (worker : Bool) :
    (postSite worker).good = true ∧ (postSite worker).target = Publish.pc := by
  cases worker <;> decide +kernel

structure Producer (p : Platform) (code : Code) (s : State) (worker : Bool) : Prop where
  window : if worker then Worker.Loaded code else Local.Loaded code
  link : Publish.Installed code
  pc : s.pc = (postSite worker).pc
  ptr : regs s 10 = middle
  base : (if worker then regs s 18 else regs s 19) = 0x4ff6b000
  writable : Stream.Readable p back
  stats : worker = true → Stream.Readable p sweeps

private theorem record_back {worker} (h : Producer p code s worker)
    (ret : t.pc = (postSite worker).pc+4)
    (base : (if worker then regs t 18 else regs t 19) = 0x4ff6b000) :
    ∃ u, Path p σ code t u ∧ u.mem = store32 t.mem back (regs t 10) ∧
      u.pc = (postSite worker).pc + (if worker then 16 else 8) := by
  have win := h.window
  cases worker with
  | false =>
    have instr : (code t.pc).bind decode = some (.sw 10 19 99 12) := by
      rw [ret];exact Local.op0 win
    refine ⟨_,write32 instr (address32 _ base) (show t.x 10 = regs t 10 from rfl) h.writable,rfl,?_⟩
    rw [store,ret];rfl
  | true =>
    have val : (code t.pc).bind decode = some (.lui 14 327531) := by
      rw [ret];exact Worker.op0 win
    let a := next t 14 0x4ff6b000
    have go : Path p σ code t a := single (by rw [one val];rfl)
    have get : (code a.pc).bind decode = some (.lw 15 14 3164) := by
      change (code (t.pc+4)).bind decode = _
      rw [ret];exact Worker.op1 win
    let b := next a 15 (load32 t.mem sweeps)
    have read : Path p σ code a b := read32 (loc:=sweeps) get (by change (0x4ff6b000:W) + _ = _;rfl) (h.stats rfl)
    have put : (code b.pc).bind decode = some (.sw 10 18 99 12) := by
      change (code (t.pc+4+4)).bind decode = _
      rw [ret];exact Worker.op2 win
    have written : Path p σ code b (store b back (regs t 10)) :=
      write32 put (address32 _ base) rfl h.writable
    refine ⟨_,.join go (.join read written),rfl,?_⟩
    change t.pc+4+4+4 = _
    rw [ret];rfl

theorem producer_image {α} (b : Box α) (x : α) (ok : Safe b) (worker : Bool)
    (h : Producer p code s worker)
    (l : Layout (mailbox p σ code (entered (postSite worker) s)))
    (owner : regs s 11 = b.back) (old : load32 s.mem middle = token b) :
    Safe (sent b x) ∧ (sent b x).data b.front = b.data b.front ∧
    (sent b x).data (sent b x).middle = x ∧
    ∃ u, Path p σ code s u ∧ u.pc = (postSite worker).pc + (if worker then 16 else 8) ∧
      load32 u.mem back = (sent b x).back ∧ load32 u.mem middle = token (sent b x) ∧
      ∀ a, ¬a-middle < 4 → ¬a-back < 4 → u.mem a = s.mem a := by
  have found : here (postSite worker) code := by
    have w := h.window
    cases worker
    · exact Local.Loaded.enter w
    · exact Worker.Loaded.enter w
  obtain ⟨good,toPost⟩ := post_link worker
  obtain ⟨go,addr,ret,_⟩ := transfer good p σ code s h.pc found
  rw [←h.ptr] at old
  obtain ⟨safe,stable,new,t,tr⟩ := publish_image b x ok h.link toPost addr l owner old
  have e18 : regs t 18 = regs s 18 := tr.kept 18 (by decide) (by decide) (by decide) (by decide)
  have e19 : regs t 19 = regs s 19 := tr.kept 19 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u,path,mem,pc⟩ := record_back h (tr.returned.trans ret) (by rw [e18,e19];exact h.base)
  refine ⟨safe,stable,new,u,.join (single go) (.join (.full tr.ran) path),pc,?_,?_,?_⟩
  · rw [mem]
    exact (Dwell.load_same t.mem back (regs t 10)).trans tr.value
  · rw [mem,←tr.token]
    have a : regs (entered (postSite worker) s) 10 = middle := h.ptr
    rw [a]
    exact Dwell.load_other (p:=back) (q:=middle) (by decide) (by decide) (by decide) _ _
  · intro a hm hb
    rw [mem,store32,ite_eq_right hb]
    exact tr.other a (by change ¬a-regs s 10 < 4;rw [h.ptr];exact hm)

end GlideRV.Bridge.Glue
