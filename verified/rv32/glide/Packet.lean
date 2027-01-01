import rv32.glide.RankCall
import rv32.glide.Admission
open P4
namespace GlideRV.Bridge.Fill
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000

structure Cell where
  raw : W
  id : W
  margin : W
  key : W

def blank : Cell := ⟨0,65535,0,0⟩

inductive Classified (c : Context) (x : Row) : Cell → Prop where
  | omitted : ¬ Allowed (regs c.entry 12) x → Classified c x blank
  | used {v k} : Allowed (regs c.entry 12) x →
      Invocation c x.score x.surface x.length (fav x.airport (regs c.entry 13)) v k →
      Classified c x ⟨v,x.airport,x.score,k⟩

def pick (old : W) (i : Nat) (cell : Cell) (id : W) :=
  if cell.id ≠ 65535 ∧ cell.id = id then UInt32.ofNat (i+1) else old

def store (m : Regs) (i : Nat) (cell : Cell) :=
  save (save (save (save m (6+i) cell.raw) (19+i) cell.id) (37+i) cell.margin) (62+i) cell.key

def agreed (m w : Regs) := ∀ j, j < 74 ∨ 84 ≤ j → w j = m j

def dest (c : Context) (i : Nat) := regs c.entry 10 + UInt32.ofNat (4*i)

-- Only live registers enter the induction. Caller-saved temporaries may
-- contain arbitrary values at the loop head.
def live (c : Context) (n : W) (i : Nat) (mine rival : W) : Known
  | 0 => some 0
  | 2 => some (stack c.entry)
  | 3 => some (regs c.entry 3)
  | 4 => some (regs c.entry 4)
  | 8 => some (regs c.entry 10)
  | 9 => some (dest c i)
  | 18 => some (cursor c i)
  | 19 => some (regs c.entry 12)
  | 20 => some (regs c.entry 13)
  | 21 => some (regs c.entry 14)
  | 22 => some n
  | 23 => some (UInt32.ofNat i)
  | 26 => some mine
  | 27 => some rival
  | _ => none

def Values (r : Known) (c : Context) (n : W) (i : Nat) (a b : W) :=
  r 0 = some 0 ∧ r 2 = some (stack c.entry) ∧ r 3 = some (regs c.entry 3) ∧
  r 4 = some (regs c.entry 4) ∧ r 8 = some (regs c.entry 10) ∧
  r 9 = some (dest c i) ∧ r 18 = some (cursor c i) ∧
  r 19 = some (regs c.entry 12) ∧ r 20 = some (regs c.entry 13) ∧
  r 21 = some (regs c.entry 14) ∧ r 22 = some n ∧ r 23 = some (UInt32.ofNat i) ∧
  r 26 = some a ∧ r 27 = some b

theorem head {c : Context} {n a b k r i m} (h : At c (pc+136) k r m)
    (v : Values r c n i a b) : At c (pc+136) k (live c n i a b) m := by
  apply h.weaken _ (fun _ _ => rfl)
  obtain ⟨z,x2,x3,x4,x8,x9,x18,x19,x20,x21,x22,x23,x26,x27⟩ := v
  intro j _ w hw
  unfold live at hw
  split at hw <;> simp_all only [Option.some.injEq,reduceCtorEq]

theorem bump (c : Context) (i : Nat) :
    dest c i+4 = dest c (i+1) ∧ cursor c i+40 = cursor c (i+1) ∧
    UInt32.ofNat i + 1 = UInt32.ofNat (i+1) := by
  simp [dest,cursor,Nat.mul_add,UInt32.ofNat_add,UInt32.add_assoc]

theorem address {p σ code s} (i off : Nat) (hi : i < 12)
    (ok : off = 5 ∨ off = 18 ∨ off = 36 ∨ off = 61) :
    let c := context p σ code s
    (dest c i + 4) + UInt32.ofNat (4*off) = c.slot (off+1+i) := by
  let c := context p σ code s
  have h : off+1+i < c.words := by change off+1+i < 74; omega
  change (dest c i+4) + _ = c.slot _
  rw [(bump c i).1,Context.slot,ite_eq_left h]
  have eq : 4*(off+1+i) = 4*(i+1)+4*off := by omega
  rw [eq,UInt32.ofNat_add, dest,UInt32.add_assoc]
  rfl

theorem store_agreed {m w : Regs} (h : agreed m w) (i : Nat) (x : Cell) :
    agreed (store m i x) (store w i x) := by
  intro j hj
  simp only [store,save,h j hj]

end GlideRV.Bridge.Fill
