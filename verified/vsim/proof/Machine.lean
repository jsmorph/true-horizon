import rv32.glide.Run
import rv32.Bytes
open P4 GlideRV
namespace VSIM
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

abbrev Bytes := W → UInt8
abbrev Words := Nat → W
def slot (a : W) (i : Nat) := a + UInt32.ofNat (4*i)
def view (m : Bytes) (a : W) : Words := fun i => load32 m (slot a i)
def put (m : Words) (i : Nat) (w : W) : Words := fun j => if j = i then w else m j
theorem load_same (m : Bytes) (addr value : UInt32) :
    load32 (store32 m addr value) addr = value := by
  have f (i : UInt32) : addr + i - addr = i := by rw [UInt32.add_comm, UInt32.add_sub_cancel]
  simp [load32, store32, f]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have cut (x : BitVec 32) {k : Nat} (hk : k < 32) :
      (x % 256#32)[k] = (decide (k < 8) && x[k]) := Nat.testBit_mod_two_pow x.toNat 8 k
  simp
  simp only [cut, BitVec.getElem_ushiftRight]
  by_cases a : i < 8
  · simp [a, show i < 16 by omega, show i < 24 by omega]
  by_cases b : i < 16
  · simp [a, b, show i < 24 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem hi]
  by_cases c : i < 24
  · simp [a, b, c, show ¬i - 8 < 8 by omega, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega, BitVec.getLsbD_eq_getElem hi]
  simp [a, b, c, show ¬i - 8 < 8 by omega, show ¬i - 16 < 8 by omega,
    show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega, BitVec.getLsbD_eq_getElem hi]

theorem load_other {p q : UInt32}
    (pfit : p.toNat + 4 ≤ 2^32) (qfit : q.toNat + 4 ≤ 2^32)
    (apart : p.toNat + 4 ≤ q.toNat ∨ q.toNat + 4 ≤ p.toNat)
    (m : Bytes) (v : UInt32) :
    load32 (store32 m p v) q = load32 m q := by
  have read (i : UInt32) (hi : i < 4) : store32 m p v (q+i) = m (q+i) := by
    unfold store32
    rw [ite_eq_right]
    simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub, UInt32.toNat_add, UInt32.reduceToNat] at *
    omega
  have h : store32 m p v q = m q := by simpa using read 0 (by decide)
  unfold load32
  rw [h, read 1 (by decide), read 2 (by decide), read 3 (by decide)]

structure Region (p : Platform) (a : W) (n : Nat) : Prop where
  short : n ≤ 512
  fit : a.toNat + 4*n ≤ 2^32
  word : ∀ i, i < n → (slot a i)%4 = 0 ∧ p.device (slot a i) = false ∧ p.mapped (slot a i) 4 = true

theorem Region.pos {p a n} (h : Region p a n) {i : Nat} (ok : i < n) :
    (slot a i).toNat = a.toNat + 4*i := by
  have := h.fit
  change (a.toNat + 4*i % 4294967296) % 4294967296 = _
  rw [Nat.mod_eq_of_lt (show 4*i < 4294967296 by omega),Nat.mod_eq_of_lt (by omega)]

theorem view_write {p a n} (h : Region p a n) {i j : Nat} (hi : i < n) (hj : j < n)
    (m : Bytes) (v : W) :
    view (store32 m (slot a i) v) a j = put (view m a) i v j := by
  unfold put view
  split
  · subst j; exact load_same _ _ _
  · have := h.fit
    have := h.pos hi
    have := h.pos hj
    apply load_other <;> omega

inductive Bin where
  | add | sub | mul | lt | band | bor | xor | copy | lit (v : Fin 2048)
  deriving DecidableEq

def Bin.eval (k : Bin) (a b : W) : W :=
  match k with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .lt => bit a b
  | .band => a &&& b
  | .bor => a ||| b
  | .xor => a ^^^ b
  | .copy => a
  | .lit v => UInt32.ofNat v.val

def Bin.op : Bin → Instr
  | .add => .add 5 5 6
  | .sub => .sub 5 5 6
  | .mul => .mul 5 5 6
  | .lt => .sltu 5 5 6
  | .band => .and 5 5 6
  | .bor => .or 5 5 6
  | .xor => .xor 5 5 6
  | .copy => .addi 5 5 0
  | .lit v => .addi 5 0 ⟨v.val,by omega⟩

structure Row where
  k : Bin
  d : Nat
  a : Nat
  b : Nat

def Row.good (r : Row) (n : Nat) := decide (r.a < n ∧ r.b < n ∧ r.d < n)
def Row.update (m : Words) (r : Row) := put m r.d (r.k.eval (m r.a) (m r.b))
def lw (i : Nat) (rd : Fin 32) := Instr.lw rd 10 (field 4096 (4*i))
def sw (i : Nat) := Instr.sw 5 10 (field 128 (4*i/32)) (field 32 (4*i))
def Row.body (r : Row) := [lw r.a 5,lw r.b 6,r.k.op,sw r.d]

def sequence (d : W → Option Instr) (c : Code) : W → List Instr → Prop
  | _,[] => True
  | pc,i::is => (c pc).bind d = some i ∧ sequence d c (pc+4) is

abbrev issued := sequence decode

def advance (s : State) (r : Fin 32) (v : W) : State := {s.setX r v with pc := s.pc+4}
variable {p : Platform} {base : W} {n : Nat} {c : Code} {σ : Nat → W}

theorem read (s : State) (ctx : Region p base n) (ptr : s.x 10 = base)
    (i : Nat) (rd : Fin 32) (hi : i < n) (inst : (c s.pc).bind decode = some (lw i rd)) :
    step p σ c s = some (advance s rd (view s.mem base i)) := by
  have ok := ctx.word i hi
  unfold slot at ok
  have hi' := ctx.short
  have val : sext 12 (field 4096 (4*i)).val = UInt32.ofNat (4*i) := by
    simp only [field,sext,Nat.mod_eq_of_lt (show 4*i < 4096 by omega),ite_eq_left (show 4*i < 2^(12-1) by omega)]
  rw [one inst]
  simp only [lw,exec,val,ptr,loadWord,ok.1,ok.2.1,ok.2.2,ne_eq,not_true_eq_false,↓reduceIte]
  rfl

theorem alu (s : State) (k : Bin) (inst : (c s.pc).bind decode = some k.op) :
    step p σ c s = some (advance s 5 (k.eval (s.x 5) (s.x 6))) := by
  rw [one inst]
  cases k with
  | lit v =>
    simp only [Bin.op,exec,Bin.eval,advance,sext,ite_eq_left (show v.val < 2^(12-1) from v.isLt),
      show s.x 0 = 0 by rfl,UInt32.zero_add]
  | copy => simp only [Bin.op,exec,Bin.eval,advance,show sext 12 (0 : Fin 4096).val = 0 from rfl,UInt32.add_zero]
  | lt => simp only [Bin.op,exec,Bin.eval,advance,flag,bit,decide_eq_true_eq]
  | _ => rfl

def write (s : State) (a : W) : State := {s with pc := s.pc+4,mem := store32 s.mem a (s.x 5)}
theorem save (s : State) (ctx : Region p base n) (ptr : s.x 10 = base)
    (i : Nat) (hi : i < n) (inst : (c s.pc).bind decode = some (sw i)) :
    step p σ c s = some (write s (slot base i)) := by
  have ok := ctx.word i hi
  unfold slot at ok
  have := ctx.short
  have val : sext 12 ((field 128 (4*i/32)).val * 32 + (field 32 (4*i)).val) = UInt32.ofNat (4*i) := by
    simp only [field]
    rw [show (4*i/32%128)*32+4*i%32 = 4*i by omega]
    exact ite_eq_left (by omega)
  rw [one inst]
  simp only [sw,exec,val,ptr,storeWord,ok.1,ok.2.1,ok.2.2,ne_eq,not_true_eq_false,↓reduceIte]
  rfl

def Preserved (a : W) (n : Nat) (s t : State) : Prop :=
  s.trace = t.trace ∧ s.reads = t.reads ∧
  (∀ i : Fin 32, i.val ≠ 5 → i.val ≠ 6 → i.val ≠ 10 → s.x i = t.x i) ∧
  (∀ b, b.toNat < a.toNat ∨ a.toNat + 4*n ≤ b.toNat → s.mem b = t.mem b)

def steps (rs : List Row) := 4*rs.length+2
def codeOf (rs : List Row) := rs.flatMap Row.body ++ [lw 0 10,ret]
def Valid (n : Nat) (rs : List Row) := 0 < n ∧ rs.all (fun r => r.good n) = true
instance (n : Nat) (rs : List Row) : Decidable (Valid n rs) := by unfold Valid;infer_instance

theorem preserve (s : State) (ctx : Region p base n) (i : Nat) (hi : i < n) (x y z : W) :
    Preserved base n s (write (advance (advance (advance s 5 x) 6 y) 5 z) (slot base i)) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro j h5 h6 _
    simp only [write,advance,State.x,State.setX]
    split
    · rfl
    · rename_i h
      simp [show (5 : Fin 32).val = 5 by rfl,show (6 : Fin 32).val = 6 by rfl,h5,h6]
  · intro b hb
    change s.mem b = store32 s.mem (slot base i) z b
    unfold store32
    rw [ite_eq_right]
    have smaller := UInt32.toNat_lt b
    have loc := ctx.pos hi
    have := ctx.fit
    simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.reduceToNat]
    omega

def agree (n : Nat) (u v : Words) := ∀ i, i < n → u i = v i

theorem execute (s : State) (ctx : Region p base n) (ptr : s.x 10 = base)
    (retOK : Address s) (rs : List Row) (ok : Valid n rs)
    (input : Words) (matchMem : agree n (view s.mem base) input)
    (found : issued c s.pc (codeOf rs)) :
    ∃ t, run p σ c (steps rs) s = some t ∧ t.pc = s.x 1 ∧ Preserved base n s t ∧
      agree n (view t.mem base) (rs.foldl Row.update input) ∧ t.x 10 = view t.mem base 0 := by
  induction rs generalizing s input with
  | nil =>
    let t := advance s 10 (view s.mem base 0)
    have h := read (σ:=σ) s ctx ptr 0 10 ok.1 found.1
    have hr : (c t.pc).bind decode = some ret := found.2.1
    have endStep : step p σ c t = some {t with pc := s.x 1} := by
      rw [one hr]
      have same : t.x 1 = s.x 1 := rfl
      simp only [ret,exec,jump,same,show sext 12 (0 : Fin 4096).val = 0 from rfl,
        UInt32.add_zero,retOK.1,retOK.2,↓reduceIte]
      rfl
    refine ⟨{t with pc := s.x 1},?_,rfl,⟨rfl,rfl,?_,fun _ _ => rfl⟩,matchMem,rfl⟩
    · change run p σ c (1+1) s = _
      rw [run,h]; change run p σ c 1 t = _
      rw [run,endStep]; rfl
    · intro j _ _ h10
      simp only [State.x,t,advance,State.setX]
      split
      · rfl
      · simp [show (10 : Fin 32).val = 10 by rfl,h10]
  | cons r rs ih =>
    obtain ⟨h0,h1⟩ := ok
    simp only [List.all_cons,Bool.and_eq_true,Row.good,decide_eq_true_eq] at h1
    have ha := h1.1.1
    have hb := h1.1.2.1
    have hd := h1.1.2.2
    let u := advance s 5 (input r.a)
    let v := advance u 6 (input r.b)
    let z := r.k.eval (input r.a) (input r.b)
    let w := advance v 5 z
    let q := write w (slot base r.d)
    have A : step p σ c s = some u := by
      rw [read s ctx ptr r.a 5 ha found.1,matchMem _ ha]
    have B : step p σ c u = some v := by
      have hb' : view u.mem base r.b = input r.b := matchMem _ hb
      rw [read u ctx (by exact ptr) r.b 6 hb found.2.1,hb']
    have C : step p σ c v = some w := alu v r.k found.2.2.1
    have D : step p σ c w = some q := save w ctx ptr r.d hd found.2.2.2.1
    have keep : Preserved base n s q := preserve s ctx r.d hd _ _ z
    have mem : agree n (view q.mem base) (Row.update input r) := by
      intro j hj
      change view (store32 s.mem (slot base r.d) z) base j = put input r.d z j
      rw [view_write ctx hd hj,put,put,matchMem j hj]
    obtain ⟨t,done,target,kept,out,res⟩ :=
      ih q ptr retOK ⟨h0,h1.2⟩ _ mem found.2.2.2.2
    refine ⟨t,?_,target,⟨keep.1.trans kept.1,keep.2.1.trans kept.2.1,
      fun i x y j => (keep.2.2.1 i x y j).trans (kept.2.2.1 i x y j),
      fun i h => (keep.2.2.2 i h).trans (kept.2.2.2 i h)⟩,out,res⟩
    rw [show steps (r::rs) = steps rs+4 by unfold steps; simp;omega]
    rw [run,A,Option.bind_some,run,B,Option.bind_some,run,C,Option.bind_some,run,D,Option.bind_some]
    exact done

def loaded (c : Code) : W → List W → Prop
  | _,[] => True
  | pc,w::ws => c pc = some w ∧ loaded c (pc+4) ws

def matchSeq (d : W → Option Instr) : List W → List Instr → Bool
  | [],[] => true
  | w::ws,i::is => decide (d w = some i) && matchSeq d ws is
  | _,_ => false

theorem fetch_all {d : W → Option Instr} {pc ws ins} (h : loaded c pc ws) (ok : matchSeq d ws ins = true) :
    sequence d c pc ins := by
  induction ws generalizing pc ins with
  | nil => cases ins <;> simp only [sequence,matchSeq,Bool.false_eq_true] at * <;> trivial
  | cons w ws ih =>
    cases ins with
    | nil => simp only [matchSeq,Bool.false_eq_true] at ok
    | cons i is =>
      simp only [matchSeq,Bool.and_eq_true,decide_eq_true_eq] at ok
      simp only [sequence,h.1,Option.bind_some]
      exact ⟨ok.1,ih h.2 ok.2⟩

def Image (pc : W) (bytes : List UInt8) (rs : List Row) (n : Nat) :=
  pc%4 = 0 ∧ pc.toNat + bytes.length ≤ 2^32 ∧ bytes.length = 4*steps rs ∧
  Valid n rs ∧ matchSeq decode (Dwell.unpack bytes) (codeOf rs) = true
instance (pc bytes rs n) : Decidable (Image pc bytes rs n) := by unfold Image;infer_instance

abbrev Rule := Words → Words → Prop

def Checked (pc : W) (bytes : List UInt8) (rs : List Row) (n : Nat) (law : Rule) :=
  Image pc bytes rs n ∧
  ∀ (p : Platform) (σ : Nat → W) (code : Code) (s : State),
    loaded code pc (Dwell.unpack bytes) → s.pc = pc → Address s → Region p (s.x 10) n →
    ∃ t, run p σ code (steps rs) s = some t ∧ t.pc = s.x 1 ∧ Preserved (s.x 10) n s t ∧
      law (view s.mem (s.x 10)) (view t.mem (s.x 10)) ∧ t.x 10 = view t.mem (s.x 10) 0

theorem check {pc bytes rs n law} (img : Image pc bytes rs n)
    (spec : ∀ x y, agree n y (rs.foldl Row.update x) → law x y) :
    Checked pc bytes rs n law := by
  refine ⟨img,?_⟩
  intro p σ code s found loc retOK region
  have layout := fetch_all found img.2.2.2.2
  rw [←loc] at layout
  obtain ⟨t,done,target,kept,out,res⟩ :=
    execute (σ:=σ) s region rfl retOK rs img.2.2.2.1 (view s.mem (s.x 10)) (fun _ _ => rfl) layout
  exact ⟨t,done,target,kept,spec _ _ out,res⟩
end VSIM
