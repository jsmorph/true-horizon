import rv32.glide.Reader
import rv32.glide.Octets
open P4 GlideRV.Channel
namespace GlideRV.Bridge.Glue
set_option maxHeartbeats 3100000
set_option maxRecDepth 6800

variable {p : Platform} {σ : Nat → W} {code : Code} {s : State}

theorem Consumer.mail {u : State} (h : Consumer p code) (arg : regs u 10 = middle) :
    Layout (mailbox p σ code u) := by
  constructor
  · intro i hi
    change i < 1 at hi
    have a : (mailbox p σ code u).slot i = middle := by
      rw [show i = 0 by omega]
      exact (UInt32.add_zero _).trans arg
    rw [a]
    exact ⟨h.atomic.1,h.atomic.2.1,h.atomic.2.2,by decide⟩
  · intro i j hi hj ne
    change i < 1 at hi
    change j < 1 at hj
    omega

abbrev Bytes := W → UInt8

-- Payload bytes, not an abstract ID. Resident compares all 960 bytes
-- relative to the true pool pointer, including padding.
def Resident (m : Bytes) (i : W) (data : Bytes) :=
  ∀ off : W, off.toNat < 960 → m (slot (load32 m array) i + off) = data off

def Isolated (m : Bytes) :=
  ∀ i : W, i.toNat < 3 → ∀ off : W, off.toNat < 960 →
    let a := slot (load32 m array) i + off
    ¬ a-middle < 4 ∧ ¬ a-front < 4 ∧ ¬ a-current < 4 ∧ ¬ a-back < 4

private theorem fixed {m n : Bytes} {loc a : W}
    (keep : ∀ x, ¬x-loc < 4 → n x = m x)
    (gap : ¬ a-loc < 4 ∧ ¬ a+1-loc < 4 ∧ ¬ a+2-loc < 4 ∧ ¬ a+3-loc < 4) :
    load32 n a = load32 m a := by
  rw [load32,load32,keep a gap.1,keep _ gap.2.1,keep _ gap.2.2.1,keep _ gap.2.2.2]

theorem empty_image (σ : Nat → W) (b : Box Bytes) (safe : Safe b) (fresh : b.fresh = false)
    (h : Consumer p code) (pc : s.pc = Reader.site.pc-8) (global : regs s 3 = gp)
    (old : load32 s.mem middle = token b) :
    ∃ t, Path p σ code s t ∧ t.pc = idle ∧ t.mem = s.mem := by
  obtain ⟨u,start,pos,addr,ret,mem,_,arg,_⟩ := consumer_args σ h pc global
  obtain ⟨t,tr⟩ := (poll_image (σ:=σ) b safe h.link pos addr (h.mail arg)
    (by rw [arg,mem,old])).1 fresh
  have endPath := branch σ h (tr.returned.trans ret)
  rw [tr.value,ite_eq_left rfl] at endPath
  refine ⟨_,start.join (.full tr.ran) |>.join endPath,rfl,?_⟩
  change t.mem = _
  have same : load32 t.mem middle = load32 s.mem middle :=
    (show load32 t.mem middle = token b by rw [←arg];exact tr.token).trans old.symm
  funext a
  by_cases near : a-middle < 4
  · have bytes := octets same _ near
    rw [UInt32.add_comm,UInt32.sub_add_cancel] at bytes
    exact bytes
  · exact (tr.other a (by rw [arg];exact near)).trans (congrFun mem _)

-- The fresh branch is split at the actual exchange. Between the two
-- paths any number of complete posts may replace the pending slot.
theorem receive_image (σ : Nat → W) (b : Box Bytes) (safe : Safe b) (fresh : b.fresh = true)
    (h : Consumer p code) (pc : s.pc = Reader.site.pc-8) (global : regs s 3 = gp)
    (owner : load32 s.mem front = b.front) (old : load32 s.mem middle = token b) :
    ∃ u, Path p σ code s u ∧ u.pc = Take.pc+12 ∧ u.mem = s.mem ∧
    ∀ (xs : List Bytes) (m : Bytes), load32 m middle = token (posts b xs) →
      Isolated m → (Resident m (posts b xs).middle ((posts b xs).data (posts b xs).middle)) →
      let b' := taken (posts b xs)
      Safe b' ∧ ∃ v, Path p σ code {u with mem := m} v ∧ v.pc = Reader.site.pc+42 ∧
        load32 v.mem front = b'.front ∧ load32 v.mem current = slot (load32 m array) b'.front ∧
        load32 v.mem middle = token b' ∧
        load32 v.mem array = load32 m array ∧ load32 v.mem back = load32 m back ∧
        ∀ off : W, off.toNat < 960 →
          v.mem (load32 v.mem current + off) = xs.getLast?.getD (b.data b.middle) off := by
  obtain ⟨a,start,pos,addr,ret,mem,reg,arg,idx⟩ := consumer_args σ h pc global
  obtain ⟨u,ran,atPC,ptr,clean,after⟩ := take_image (σ:=σ) b safe fresh h.link pos addr
    (h.mail arg) (idx.trans owner) (by rw [arg,mem,old])
  refine ⟨u,start.join (.full ran),atPC,clean.trans mem,?_⟩
  intro xs m tag apart data
  obtain ⟨ok,latest,t,w,tr,nz,bits,back,saved⟩ := after xs m (by rw [arg,tag])
  have base : regs {u with mem := m} 10 = middle := ptr.trans arg
  have same (x : W) (hx : ¬x-middle < 4) : t.mem x = m x := tr.other x (by rw [base];exact hx)
  have pool : load32 t.mem array = load32 m array := fixed same (by decide)
  obtain ⟨v,path,done,own,point,stable⟩ := adopt σ h (back.trans ret)
    ((saved 3 (by decide) (by decide)).trans reg) (by rw [tr.value];exact nz)
    (taken (posts b xs)).front (by rw [tr.value];exact bits)
  rw [pool] at point
  have keep (x : W) (ha : ¬x-front < 4) (hb : ¬x-current < 4) (hc : ¬x-middle < 4) :
      v.mem x = m x := (stable x ha hb).trans (same x hc)
  refine ⟨ok,v,(.full tr.ran : Path p σ code _ _).join path,done,own,point,?_,?_,?_,?_⟩
  · have word := tr.token
    rw [base] at word
    rw [←word,load32,load32,stable _ (by decide) (by decide),stable _ (by decide) (by decide),
      stable _ (by decide) (by decide),stable _ (by decide) (by decide)]
  · rw [load32,load32,keep _ (by decide) (by decide) (by decide),keep _ (by decide) (by decide) (by decide),
      keep _ (by decide) (by decide) (by decide),keep _ (by decide) (by decide) (by decide)]
  · rw [load32,load32,keep _ (by decide) (by decide) (by decide),keep _ (by decide) (by decide) (by decide),
      keep _ (by decide) (by decide) (by decide),keep _ (by decide) (by decide) (by decide)]
  · intro off ho
    obtain ⟨m1,m2,m3,_⟩ := apart _ ok.consumer off ho
    rw [point,stable _ m2 m3,same _ m1,←latest]
    exact data off ho
end GlideRV.Bridge.Glue
