import rv32.glide.Epilogue
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

-- The input frame contract is about the caller's return addresses
-- and saved pointers. It does not constrain any score or display bits.
structure Saved (sp : W) (f : Bool) (dest : W) (m : Bytes) : Prop where
  spare : load32 m (sp+156) = 0x40105084
  field : load32 m (sp+152) = row sp f
  judge : load32 m (sp+364) = returnPC f
  result : load32 m (sp+360) = dest

def afterSpare (sp : W) (f : Bool) (m : Bytes) (v : Values) :=
  callMemory (saveSpare m (row sp f+12) v 0 4 8) v.scratch (sp+160) (sp+160+28)

def finalMemory (sp : W) (f : Bool) (m : Bytes) (v : Values) :=
  store32 (afterSpare sp f m v) (row sp f+28) v.seconds

-- Compare offsets modulo 2^32. All addresses in the proof are
-- relative to the entry sp. Hardware still requires valid stack RAM.
def clean (f : Bool) (k : W) :=
  (k-160).toNat < 416 ∧ 84 ≤ (k-(160+28)).toNat ∧
  ¬k-(row 0 f+12) < 4 ∧ ¬k-(row 0 f+(12+4)) < 4 ∧
  ¬(k-(row 0 f+(12+8))).toNat < 1 ∧ ¬k-(row 0 f+28) < 4

private theorem same (sp : W) (f : Bool) (k : W) (h : clean f k) (m : Bytes) (v : Values) :
    afterSpare sp f m v (sp+k) = m (sp+k) ∧ finalMemory sp f m v (sp+k) = m (sp+k) := by
  have addr : row sp f = sp + row 0 f := by simp [row,UInt32.add_assoc]
  obtain ⟨lo,hi,a,b,c,d⟩ := h
  have first : afterSpare sp f m v (sp+k) = m (sp+k) := by
    simp only [afterSpare,saveSpare,addr,callMemory,patch,store32,UInt32.add_assoc,
      UInt32.add_zero,delta,lo,hi,a,b,c,ite_true,ite_false,and_self]
  refine ⟨first,?_⟩
  rw [finalMemory,store32,addr,UInt32.add_assoc,delta,ite_eq_right d,first]

def cleanWord (f : Bool) (k : W) :=
  clean f k ∧ clean f (k+1) ∧ clean f (k+2) ∧ clean f (k+3)

instance (f : Bool) (k : W) : Decidable (cleanWord f k) := by
  unfold cleanWord clean
  infer_instance

theorem unchanged (sp : W) (f : Bool) (k : W) (h : cleanWord f k) (m : Bytes) (v : Values) :
    load32 (afterSpare sp f m v) (sp+k) = load32 m (sp+k) ∧
    load32 (finalMemory sp f m v) (sp+k) = load32 m (sp+k) := by
  obtain ⟨z,a,b,c⟩ := h
  obtain ⟨h0,g0⟩ := same sp f _ z m v
  obtain ⟨h1,g1⟩ := same sp f _ a m v
  obtain ⟨h2,g2⟩ := same sp f _ b m v
  obtain ⟨h3,g3⟩ := same sp f _ c m v
  simp only [load32,UInt32.add_assoc,h0,h1,h2,h3,g0,g1,g2,g3,and_self]

theorem returned (sp dest : W) (f : Bool) (m : Bytes) (v : Values) (rest : State)
    (saved : Saved sp f dest m) :
    let u := finish rest (sp+368) dest (returnPC f) (finalMemory sp f m v)
    execute sp (row sp f+12) m v rest = some u ∧
    regs u 8 = dest ∧ u.pc = returnPC f ∧ Work.src u f 6 = row sp f+24 ∧
    Work.word u f 6 = load32 m (row sp f+24) := by
  have judge := (unchanged sp f 364 (by cases f <;> decide +kernel) m v).1.trans saved.judge
  have result := (unchanged sp f 360 (by cases f <;> decide +kernel) m v).2.trans saved.result
  have pc : returnPC f &&& 0xfffffffe = returnPC f := by cases f <;> rfl
  let u := finish rest (sp+368) dest (returnPC f) (finalMemory sp f m v)
  have loc : Work.src u f 6 = row sp f+24 := by
    change sp+368+UInt32.ofNat ((if f then 168 else 112)+4*6) = _
    cases f <;> rw [row,UInt32.add_assoc (sp+368)] <;> rfl
  refine ⟨?_,rfl,rfl,loc,?_⟩
  · rw [execute,return_code.1]
    change resume _ sp (row sp f+12) m v rest = _
    simp only [resume,saved.spare,saved.field,return_code.2.1]
    change some (finish rest (sp+160+208) (load32 (finalMemory sp f m v) (sp+160+200))
      (load32 (afterSpare sp f m v) (sp+160+204) &&& 0xfffffffe) (finalMemory sp f m v)) = _
    rw [UInt32.add_assoc sp,UInt32.add_assoc sp,UInt32.add_assoc sp]
    change some (finish rest (sp+368) (load32 (finalMemory sp f m v) (sp+360))
      (load32 (afterSpare sp f m v) (sp+364) &&& 0xfffffffe) (finalMemory sp f m v)) = _
    rw [result,judge,pc]
  · change Work.word u f 6 = _
    rw [Work.word,loc]
    have addr : row sp f+24 = sp+(row 0 f+24) := by simp [row,UInt32.add_assoc]
    rw [addr]
    exact (unchanged sp f _ (by cases f <;> decide +kernel) m v).2
end GlideRV.Bridge.Glue.Flow
