import rv32.glide.GeoSpill
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def residual (lib : ROM) (s : State) (east : Bool) :=
  (lib.sub (sample s east) (active s east)).positive

theorem axis (σ : Nat → W) (lib : ROM) (east : Bool) (loaded : Loaded code)
    (pc : s.pc = front east) (h : Inputs p s east) (prior : east = true → Carry s true)
    (access : Read2 p constant) (init : east = false → readPair s.mem constant = tolerance) :
    ∃ t, Steps p σ code lib s t (if east then 17 else 22) ∧ t.pc = branch east ∧ Fixed s t ∧
      t.mem = spill s.mem (regs s 2) (slotAt east) (residual lib s east) ∧
      regs t 10 = answer lib (sample s east) (active s east) ∧ Carry t true := by
  obtain ⟨a,one,pa,fa,ma,x,y,ka⟩ := prepare σ lib east loaded pc h prior
  obtain ⟨b,two,pb,fb,mb,d,kb⟩ := subtract p σ lib east loaded pa ka
  obtain ⟨c,three,pc',fc,mc,mag,kc⟩ :=
    magnitude σ lib east loaded pb kb access (fun e => by rw [mb,ma,init e])
  have fixed := (fa.join fb).join fc
  obtain ⟨u,four,pu,fu,mu,back,limit,ku⟩ := restore σ lib east loaded pc' kc (h.move fixed)
  obtain ⟨t,five,pt,ft,mt,res,kt⟩ := compare_call p σ lib east loaded pu ku
  have run := (((one.join two).join three).join four).join five
  refine ⟨t,?_,pt,(fixed.join fu).join ft,?_,?_,kt⟩
  · cases east <;> exact run
  · rw [mt,mu,mc,mb,ma,fixed.sp,mag,d,x,y];rfl
  · rw [res,back,mag,d,x,y,limit];rfl

-- Each of the four locations is a word, including across address wrap.
def Outside (sp a : W) :=
  ∀ k : W, k = 64 ∨ k = 68 ∨ k = 72 ∨ k = 76 → ¬a-(sp+k) < 4

def Frame (s t : State) := ∀ a, Outside (regs s 2) a → t.mem a = s.mem a

theorem Frame.join (m : Frame s t) (f : Fixed s t) (n : Frame t u) : Frame s u :=
  fun a h => (n a (by rw [f.sp];exact h)).trans (m a h)

theorem frame_spill {east : Bool} {v : Pair}
    (m : t.mem = spill s.mem (regs s 2) (slotAt east) v) : Frame s t := by
  intro a h
  rw [m,spill,store32,ite_eq_right (h _ (by cases east <;> decide +kernel)),
    store32,ite_eq_right (h _ (by cases east <;> decide +kernel))]

structure Map (p : Platform) (s : State) : Prop where
  valid : p.normal (regs s 18+896) = true
  ram : p.device (regs s 18+896) = false
  args : ∀ east, Inputs p s east
  limit : Read2 p constant
  lo : some (load32 s.mem constant) = low.word
  hi : some (load32 s.mem (constant+4)) = high.word
  result : ∀ i : W, i.toNat < 960 → Outside (regs s 2) (regs s 18+i)
  panel : ∀ i : W, 872 ≤ i → i ≤ 897 → Outside (regs s 2) (regs s 27+i)

theorem Map.limit_loaded (h : Map p s) : readPair s.mem constant = tolerance := by
  have lim := linked.2.2.2
  rw [readPair,Option.some.inj (h.lo.trans lim.1),Option.some.inj (h.hi.trans lim.2.1)]

theorem Frame.word (m : Frame s t) {a : W}
    (out : ∀ j : W, j.toNat < 4 → Outside (regs s 2) (a+j)) :
    load32 t.mem a = load32 s.mem a := by
  rw [load32,load32,m a (by simpa using out 0 (by decide)),m _ (out 1 (by decide)),
    m _ (out 2 (by decide)),m _ (out 3 (by decide))]

theorem Frame.pair (m : Frame s t) {a : W}
    (out : ∀ j : W, j.toNat < 8 → Outside (regs s 2) (a+j)) :
    readPair t.mem a = readPair s.mem a := by
  rw [readPair,readPair,m.word (fun j hj => out j (by omega)),m.word]
  intro j hj
  rw [UInt32.add_assoc]
  exact out _ (by rw [UInt32.toNat_add];simp only [UInt32.reduceToNat];omega)

theorem longitude (h : Map p s) (f : Fixed s t) (m : Frame s t) :
    sample t true = sample s true ∧ active t true = active s true := by
  rw [sample,sample,active,active,f.data,f.pane]
  constructor
  · apply m.pair
    intro j hj
    rw [UInt32.add_assoc]
    apply h.result
    change (912+j).toNat < _
    rw [UInt32.toNat_add];simp only [UInt32.reduceToNat];omega
  · apply m.pair
    intro j hj
    rw [UInt32.add_assoc]
    apply h.panel <;> simp only [requested,↓reduceIte,UInt32.le_iff_toNat_le,UInt32.toNat_add,
      UInt32.reduceToNat] <;> omega

end GlideRV.Bridge.Glue.Flow.Geo
