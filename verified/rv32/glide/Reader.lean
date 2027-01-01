import rv32.glide.Owners
open P4 GlideRV.Channel
namespace GlideRV.Bridge.Glue
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000

variable {p : Platform} {σ : Nat → W} {code : Code} {s t : State}

structure Consumer (p : Platform) (code : Code) : Prop where
  window : Reader.Loaded code
  link : Take.Installed code
  writable : Stream.Readable p front
  pointer : Stream.Readable p array
  active : Stream.Readable p current
  atomic : Stream.Readable p middle

theorem take_link : Reader.site.good = true ∧ Reader.site.target = Take.pc := by decide +kernel

theorem consumer_args (σ : Nat → W) (h : Consumer p code)
    (pc : s.pc = Reader.site.pc-8) (global : regs s 3 = gp) :
    ∃ u, Path p σ code s u ∧ u.pc = Take.pc ∧ Address u ∧
      u.x 1 = Reader.site.pc+4 ∧ u.mem = s.mem ∧ regs u 3 = gp ∧
      regs u 10 = middle ∧ regs u 11 = load32 s.mem front := by
  have fetch : (code s.pc).bind decode = some (.lw 11 3 2572) := by rw [pc];exact Reader.op0 h.window
  let a := next s 11 (load32 s.mem front)
  have read : Path p σ code s a := read32 (loc:=front) fetch
    (by change regs s 3 + _ = _;rw [global];rfl) h.writable
  have arg : (code a.pc).bind decode = some (.addi 10 3 2568) := by
    change (code (s.pc+4)).bind decode = _;rw [pc];exact Reader.op1 h.window
  let b := next a 10 middle
  have step : Path p σ code a b := by
    apply single
    rw [one arg]
    change some (next a 10 (regs s 3 + sext 12 2568)) = _
    rw [global];rfl
  obtain ⟨call,ra,ret,_⟩ := transfer take_link.1 p σ code b
    (by change s.pc+4+4 = _;rw [pc];rfl) h.window.enter
  exact ⟨_,.join read (.join step (single call)),take_link.2,ra,ret,rfl,global,rfl,rfl⟩

def slot (base i : W) := base + i*960
def idle := Reader.site.pc+4+bOffset 0 31 11 0

theorem branch (σ : Nat → W) (h : Consumer p code)
    (pc : t.pc = Reader.site.pc+4) :
    Path p σ code t {t with pc := if regs t 10 = 0 then idle else t.pc + 4} := by
  have op : (code t.pc).bind decode = some (.beq 10 0 0 31 11 0) := by
    rw [pc];exact Reader.op2 h.window
  apply single
  rw [one op]
  change (if regs t 10 = 0 then jump t (t.pc + bOffset 0 31 11 0) else some {t with pc := t.pc+4}) = _
  split
  · rw [pc];exact ite_eq_left (by decide : idle%2 = 0)
  · rfl

-- Mask the returned token, multiply by the actual 960-byte Result stride,
-- and store both the new front index and its pointer.
theorem adopt (σ : Nat → W) (h : Consumer p code)
    (pc : t.pc = Reader.site.pc+4) (global : regs t 3 = gp) (yes : regs t 10 ≠ 0)
    (i : W) (idx : regs t 10 &&& 3 = i) :
    ∃ u, Path p σ code t u ∧ u.pc = Reader.site.pc+42 ∧
      load32 u.mem front = i ∧ load32 u.mem current = slot (load32 t.mem array) i ∧
      ∀ a, ¬a-front < 4 → ¬a-current < 4 → u.mem a = t.mem a := by
  have start := branch σ h pc
  rw [ite_eq_right yes] at start
  let a := {t with pc := t.pc+4}
  let b := Short.eval (.andi 2 3) a
  have mask : Path p σ code a b := .half (by
    change (code (t.pc+4)).bind short = _
    rw [pc];exact Reader.op3 h.window)
  have val : b.x 10 = i := idx
  let c := next b 15 960
  have size : Path p σ code b c := by
    have op : (code b.pc).bind decode = some (.addi 15 0 960) := by
      change (code (t.pc+4+2)).bind decode = _;rw [pc];exact Reader.op4 h.window
    apply single
    rw [one op];rfl
  let d := next c 15 (i*960)
  have mul : Path p σ code c d := by
    have op : (code c.pc).bind decode = some (.mul 15 10 15) := by
      change (code (t.pc+4+2+4)).bind decode = _;rw [pc];exact Reader.op5 h.window
    apply single
    rw [one op]
    change some (next c 15 (b.x 10*960)) = _
    rw [val]
  let e := next d 14 0x4ff6b000
  have high : Path p σ code d e := by
    have op : (code d.pc).bind decode = some (.lui 14 327531) := by
      change (code (t.pc+4+2+4+4)).bind decode = _;rw [pc];exact Reader.op6 h.window
    apply single
    rw [one op];rfl
  let f := next e 18 (load32 t.mem array)
  have get : Path p σ code e f := by
    have op : (code e.pc).bind decode = some (.lw 18 14 3184) := by
      change (code (t.pc+4+2+4+4+4)).bind decode = _;rw [pc];exact Reader.op7 h.window
    exact read32 (loc:=array) op (by change (0x4ff6b000:W) + _ = _;rfl) h.pointer
  let g := next f 14 0x4ff6b000
  have upper : Path p σ code f g := by
    have op : (code f.pc).bind decode = some (.lui 14 327531) := by
      change (code (t.pc+4+2+4+4+4+4)).bind decode = _;rw [pc];exact Reader.op8 h.window
    apply single
    rw [one op];rfl
  let j := store g front i
  have update : Path p σ code g j := by
    have op : (code g.pc).bind decode = some (.sw 10 3 80 12) := by
      change (code (t.pc+4+2+4+4+4+4+4)).bind decode = _;rw [pc];exact Reader.op9 h.window
    exact write32 op (by change regs t 3 + _ = _;rw [global];rfl) val h.writable
  let k := Short.eval (.li 22 1) j
  have flag : Path p σ code j k := .half (by
    change (code (t.pc+4+2+4+4+4+4+4+4)).bind short = _
    rw [pc];exact Reader.op10 h.window)
  let l := Short.eval (.add 18 15) k
  have add : Path p σ code k l := .half (by
    change (code (t.pc+4+2+4+4+4+4+4+4+2)).bind short = _
    rw [pc];exact Reader.op11 h.window)
  let v := slot (load32 t.mem array) i
  have save : Path p σ code l (store l current v) := by
    have op : (code l.pc).bind decode = some (.sw 18 14 99 8) := by
      change (code (t.pc+4+2+4+4+4+4+4+4+2+2)).bind decode = _;rw [pc];exact Reader.op12 h.window
    exact write32 op (by change (0x4ff6b000:W) + _ = _;rfl) rfl h.active
  have path := start.join mask |>.join size |>.join mul |>.join high |>.join get |>.join upper
  refine ⟨_,path.join update |>.join flag |>.join add |>.join save,?_,?_,?_,?_⟩
  · change t.pc+4+2+4+4+4+4+4+4+2+2+4 = _;rw [pc];rfl
  · exact (Dwell.load_other (p:=current) (q:=front) (by decide) (by decide) (by decide)
      (store32 t.mem front i) v).trans (Dwell.load_same _ _ _)
  · exact Dwell.load_same _ _ _
  · intro a hf hc
    change store32 (store32 t.mem front i) current v a = _
    rw [store32,ite_eq_right hc,store32,ite_eq_right hf]
end GlideRV.Bridge.Glue
