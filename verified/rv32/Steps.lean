import LeanExe.RV32.Machine
import Horizon.Better

open LeanExe.RV32
namespace Dwell
abbrev Mem := UInt32 → UInt8
abbrev Code := UInt32 → Option UInt32

-- A word in the panel's state object. The platform need only provide ordinary
-- memory for this object, and device input is arbitrary.
def Slot (base addr : UInt32) : Prop :=
  addr % 4 = 0 ∧ base.toNat ≤ addr.toNat ∧ addr.toNat + 4 ≤ base.toNat + 8216

structure Context where
  P : Platform
  σ : Nat → UInt32
  init : State
  base : UInt32
  ptr : init.x 5 = base
  ram : ∀ addr, Slot base addr → P.device addr = false ∧ P.mapped addr 4 = true

-- Reify only the three clobbers. All other registers, the device trace and
-- the device read counter come from the state at entry.
def snap (c : Context) (pc a b d : UInt32) (m : Mem) : State :=
  { c.init with pc, mem := m, regs := fun r =>
    if r.val = 0 then a else if r.val = 5 then b else if r.val = 6 then d else c.init.regs r }

variable (c : Context) (pc a b d : UInt32) (m : Mem)

theorem start (h : c.init.pc = pc) :
    snap c pc (c.init.x 1) (c.init.x 6) (c.init.x 7) c.init.mem = c.init := by
  have r : (snap c pc (c.init.x 1) (c.init.x 6) (c.init.x 7) c.init.mem).regs = c.init.regs := by
    funext i
    simp only [snap]
    split
    · rename_i h0
      have : i = 0 := Fin.ext h0
      subst i; rfl
    split
    · rename_i h5
      have : i = 5 := Fin.ext h5
      subst i; rfl
    split
    · rename_i h6
      have : i = 6 := Fin.ext h6
      subst i; rfl
    · rfl
  simp only [snap] at r
  unfold snap
  rw [r, ← h]

theorem set1 (v : UInt32) :
    (snap c pc a b d m).setX 1 v = snap c pc v b d m := by
  simp [State.setX, snap]
  funext i
  repeat' split
  all_goals first | rfl | omega

theorem set6 (v : UInt32) :
    (snap c pc a b d m).setX 6 v = snap c pc a v d m := by
  simp [State.setX, snap]
  funext i
  repeat' split
  all_goals first | rfl | omega

theorem set7 (v : UInt32) :
    (snap c pc a b d m).setX 7 v = snap c pc a b v m := by
  simp [State.setX, snap]
  funext i
  repeat' split
  all_goals first | rfl | omega

theorem x5 : (snap c pc a b d m).x 5 = c.base := c.ptr

theorem readRam (addr : UInt32) (h : Slot c.base addr) :
    loadWord c.P c.σ (snap c pc a b d m) addr =
      some (load32 m addr, snap c pc a b d m) := by
  simp [loadWord, h.1, (c.ram addr h).1, (c.ram addr h).2, snap]

theorem writeRam (addr v : UInt32) (h : Slot c.base addr) :
    storeWord c.P (snap c pc a b d m) addr v =
      some (snap c pc a b d (store32 m addr v)) := by
  simp [storeWord, h.1, (c.ram addr h).1, (c.ram addr h).2, snap]

def Reaches (code : Code) (Q : State → Prop) (p x y z : UInt32) (mem : Mem) : Prop :=
  ∃ n t, run c.P c.σ code n (snap c p x y z mem) = some t ∧ Q t

theorem advance {code : Code} {Q : State → Prop} {pc' a' b' d' : UInt32} {m' : Mem}
    (next : step c.P c.σ code (snap c pc a b d m) = some (snap c pc' a' b' d' m'))
    (k : Reaches c code Q pc' a' b' d' m') : Reaches c code Q pc a b d m := by
  obtain ⟨n, t, hn, ht⟩ := k
  exact ⟨n+1, t, by rw [run, next]; exact hn, ht⟩

theorem execute (code : Code) (i : Instr)
    (h : (code pc).bind decode = some i) :
    step c.P c.σ code (snap c pc a b d m) = exec c.P c.σ i (snap c pc a b d m) := by
  change ((code pc).bind fun w => (decode w).bind (fun j => exec c.P c.σ j (snap c pc a b d m))) = _
  rw [← Option.bind_assoc, h]
  rfl

end Dwell
