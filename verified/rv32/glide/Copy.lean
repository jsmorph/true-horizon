import rv32.glide.Exchange
open P4
namespace GlideRV.Bridge.Glue.Work
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500

-- Entry is the return from Sweep::judge. The worker still owns the
-- Result. A listed field uses the old count, a destination uses byte 920.
def countAt (s : State) := regs s 8 + 412
def count (s : State) := load32 s.mem (countAt s)
def src (s : State) (listed : Bool) (i : Nat) :=
  regs s 2 + UInt32.ofNat ((if listed then 168 else 112)+4*i)
def word (s : State) (listed : Bool) (i : Nat) := load32 s.mem (src s listed i)
def dst (s : State) (listed : Bool) (i : Nat) :=
  (if listed then count s*40 + regs s 8 else regs s 8) +
    UInt32.ofNat ((if listed then 416 else 920)+4*i)
def initial (s : State) (listed : Bool) :=
  if listed then store32 s.mem (countAt s) (count s+1) else s.mem
def copied (s : State) (listed : Bool) : Nat → Bytes
  | 0 => initial s listed
  | i+1 => store32 (copied s listed i) (dst s listed i) (word s listed i)

structure Ranges (p : Platform) (s : State) (f : Bool) : Prop where
  room : (regs s 8).toNat + 960 ≤ 2^32
  available : f = true → (count s).toNat < 12
  index : f = true → Stream.Readable p (countAt s)
  stack : ∀ i, i < 10 → Stream.Readable p (src s f i)
  writable : ∀ i, i < 10 → Stream.Readable p (dst s f i)
  frame : ∀ i, i < 10 → (src s f i).toNat + 4 ≤ 2^32 ∧
    ((src s f i).toNat + 4 ≤ (regs s 8).toNat ∨ (regs s 8).toNat+960 ≤ (src s f i).toNat)

variable {p : Platform} {σ : Nat → W} {code : Code} {s t : State} {f : Bool}

theorem count_pos (h : Ranges p s f) : (countAt s).toNat = (regs s 8).toNat+412 := by
  have room := h.room
  rw [countAt,UInt32.toNat_add,Nat.mod_eq_of_lt (by simp only [UInt32.reduceToNat];omega)]
  rfl

theorem read_stack (h : Ranges p s true) (i : Nat) (hi : i < 10) :
    load32 (initial s true) (src s true i) = word s true i := by
  obtain ⟨fit,gap⟩ := h.frame i hi
  have room := h.room
  exact Dwell.load_other (p:=countAt s) (q:=src s true i)
    (by rw [count_pos h];omega) fit (by rw [count_pos h];omega) _ _

theorem stack_load {d : Fin 32} {k v : W}
    (op : (code t.pc).bind stackOp = some (d,k)) (normal : Stream.Readable p (t.x 2+k))
    (value : load32 t.mem (t.x 2+k) = v) :
    Path p σ code t {t.setX d v with pc := t.pc+2} := by
  rw [←value]
  exact .stack op normal

def offset (s : State) (f : Bool) := if f then 416+40*(count s).toNat else 920

theorem bounds (h : Ranges p s f) : 416 ≤ offset s f ∧ offset s f + 40 ≤ 960 := by
  cases f
  · simp [offset]
  · have := h.available rfl
    simp only [offset,ite_true]
    omega

theorem position (h : Ranges p s f) (i : Nat) (hi : i < 10) :
    (dst s f i).toNat = (regs s 8).toNat + offset s f + 4*i := by
  have room := h.room
  have nat (n : Nat) : (UInt32.ofNat n).toNat = n % 2^32 := rfl
  cases f with
  | false =>
    simp only [dst,offset,Bool.false_eq_true,ite_false,UInt32.toNat_add,nat]
    rw [Nat.mod_eq_of_lt (show 920+4*i < 2^32 by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  | true =>
    have n := h.available rfl
    simp only [dst,offset,ite_true,UInt32.toNat_add,UInt32.toNat_mul,nat,
      UInt32.reduceToNat]
    rw [Nat.mod_eq_of_lt (show (count s).toNat*40 < 2^32 by omega),
        Nat.mod_eq_of_lt (show (count s).toNat*40+(regs s 8).toNat < 2^32 by omega),
        Nat.mod_eq_of_lt (show 416+4*i < 2^32 by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem read_copy (h : Ranges p s f) {i n : Nat} (hi : i < n) (hn : n ≤ 10) :
    load32 (copied s f n) (dst s f i) = word s f i := by
  induction n with
  | zero => omega
  | succ j ih =>
    rw [copied]
    by_cases same : i = j
    · subst j;exact Dwell.load_same _ _ _
    have room := h.room
    have limit := bounds h
    have jpos := position h j (by omega)
    have ipos := position h i (by omega)
    refine Eq.trans (b:=load32 (copied s f j) (dst s f i)) ?_ ?_
    · exact Dwell.load_other (p:=dst s f j) (q:=dst s f i) (by omega) (by omega) (by omega) _ _
    exact ih (by omega) (by omega)

theorem read_count (h : Ranges p s f) {n : Nat} (hn : n ≤ 10) :
    load32 (copied s f n) (countAt s) = if f then count s+1 else count s := by
  induction n with
  | zero => cases f; rfl; exact Dwell.load_same _ _ _
  | succ j ih =>
    have room := h.room
    have limit := bounds h
    have jpos := position h j (by omega)
    have cp := count_pos h
    rw [copied]
    refine Eq.trans (b:=load32 (copied s f j) (countAt s)) ?_ ?_
    · exact Dwell.load_other (p:=dst s f j) (q:=countAt s) (by omega) (by omega) (by omega) _ _
    exact ih (by omega)

theorem outside (a : W) (hc : f = true → ¬a-countAt s < 4)
    (other : ∀ i, i < 10 → ¬a-dst s f i < 4) {n : Nat} (hn : n ≤ 10) :
    copied s f n a = s.mem a := by
  induction n with
  | zero =>
    cases f
    · rfl
    · simp only [copied,initial,ite_true,store32,ite_eq_right (hc rfl)]
  | succ j ih =>
    rw [copied,store32,ite_eq_right (other j (by omega))]
    exact ih (by omega)

structure Stored (p : Platform) (σ : Nat → W) (code : Code) (s t : State)
    (f : Bool) (stop : W) : Prop where
  executed : Path p σ code s t
  endPC : t.pc = stop
  memory : t.mem = copied s f 10

theorem Stored.result {stop} (h : Ranges p s f) (run : Stored p σ code s t f stop) :
    load32 t.mem (countAt s) = (if f then count s+1 else count s) ∧
    (∀ i, i < 10 → load32 t.mem (dst s f i) = word s f i) ∧
    (∀ a, (f = true → ¬a-countAt s < 4) → (∀ i, i < 10 → ¬a-dst s f i < 4) → t.mem a = s.mem a) := by
  rw [run.memory]
  exact ⟨read_count h (by decide),fun _ hi => read_copy h hi (by decide),
    fun a hc ho => outside a hc ho (by decide)⟩
end GlideRV.Bridge.Glue.Work
