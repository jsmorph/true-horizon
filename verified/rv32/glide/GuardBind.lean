import rv32.glide.GuardAccept
open P4
namespace GlideRV.Bridge.Glue.Flow.Guard
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {r : Bytes} {k : Nat}

structure Layout (p : Platform) (s : State) : Prop extends Access p s where
  protectedLimit : ∀ j : W, j.toNat < 4 → Geo.Outside (regs s 2) (boundary.pc+j)
  separated : ∀ j : W, j.toNat < 960 → ¬regs s 18+j-(regs s 27+898) < 4

theorem Layout.move (h : Layout p s) (f : Geo.Fixed s t) (frame : Geo.Frame s t) :
    Layout p t := by
  refine ⟨⟨h.limit,?_,?_,?_⟩,?_,?_⟩
  · rw [frame.word h.protectedLimit];exact h.bits
  · rw [f.pane];exact h.byte
  · rw [f.data];exact h.fields
  · rw [f.sp];exact h.protectedLimit
  · rw [f.data,f.pane];exact h.separated

theorem place (cap : (sizeWord r).toNat ≤ 12) (chosen : Listed.resultOffset r s = some k) :
    Place r k := by
  apply located (id:=Listed.selected s) (sign:=if Geo.requests r s then 0x80000000 else 0) cap
  unfold Listed.resultOffset at chosen
  by_cases matches' : Geo.requests r s
  · rw [ite_eq_left matches'] at chosen
    rw [ite_eq_left matches',locate,ite_eq_right (by decide)];exact chosen
  · rw [ite_eq_right matches'] at chosen
    rw [ite_eq_right matches',locate,ite_eq_left (by decide)];exact chosen

theorem readable (map : Access p s) (place : Place r k)
    (ptr : regs s 20 = regs s 18+UInt32.ofNat k) : ReadTen p s := by
  intro i hi
  have lim := place.bound
  rw [ptr,UInt32.add_assoc,←UInt32.ofNat_add]
  apply map.fields
  · rcases place with eq|⟨j,_,eq⟩ <;> omega
  · omega

theorem raw_word (same : SameResult (view s) r) (place : Place r k)
    (ptr : regs s 20 = regs s 18+UInt32.ofNat k) :
    raw s = load32 r (UInt32.ofNat k+12) := by
  have lim := place.bound
  rw [raw,ptr,UInt32.add_assoc,Listed.value,same.word]
  simp only [UInt32.toNat_add,UInt32.toNat_ofNat',UInt32.reduceToNat]
  omega

theorem preserved (h : Layout p s) (same : SameResult (view s) r)
    (fixed : Geo.Fixed s t) {x : W} (mem : t.mem = flag s x) : SameResult (view t) r := by
  intro i hi
  have sep := h.separated i hi
  simp only [UInt32.lt_iff_toNat_lt,UInt32.reduceToNat] at sep
  rw [view,fixed.data,mem,flag,patch,ite_eq_right (by omega)]
  exact same i hi

def Displayed (r : Bytes) (s : State) (k : Nat) :=
  ∀ d i, (d,i) ∈ dest.zipIdx → s.x d = load32 r (UInt32.ofNat k+UInt32.ofNat (4*i))

theorem delivered (same : SameResult (view t) r) (out : Outcome s t true) (place : Place r k)
    (ptr : regs s 20 = regs s 18+UInt32.ofNat k) : Displayed r t k := by
  intro d i op
  have row := place.bound
  have bound : i < 10 := by
    have check : dest.zipIdx.all (fun a => decide (a.2 < 10)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check _ op)
  rw [out.values rfl d i op,ptr,←out.stable.data,UInt32.add_assoc,Listed.value,same.word]
  rw [UInt32.toNat_add,UInt32.toNat_ofNat',UInt32.toNat_ofNat']
  omega

end GlideRV.Bridge.Glue.Flow.Guard
