import rv32.glide.Corridor
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

-- Inputs represent an arbitrary branch schedule, arbitrary direct store
-- values, and the private memory of micros and the comparison engine.
-- Callees must return and respect this interface. No assumption is made
-- about their numerical results or success status.
structure Environment where
  branch : W → Bytes → Bool
  value : W → Bytes → W
  privateByte : W → Bool
  call : W → W → Bytes → Bytes

def Environment.change (e : Environment) (panel sp pc : W) (m : Bytes) : Event → Bytes
  | .panel k n => patch m (panel+k) (e.value pc m) n
  | .stats k n => patch m (counterBase+k) (e.value pc m) n
  | .stack k n => patch m (sp+k) (e.value pc m) n
  | .external dest => fun a =>
      if e.privateByte a || (dest == shadowCall &&
          (((a-panel).toNat ≥ 392 && (a-panel).toNat < 427) ||
           ((a-sp).toNat ≥ 296 && (a-sp).toNat < 308))) then e.call pc dest m a
      else m a

def walk (e : Environment) (panel sp : W) : Tree → Bytes → Bytes
  | .finish, m => m
  | .write pc event rest, m => walk e panel sp rest (e.change panel sp pc m event)
  | .fork pc l r, m =>
      if e.branch pc m then walk e panel sp l m else walk e panel sp r m

def avoids (a base : W) (lo hi : Nat) := (a-base).toNat < lo ∨ hi ≤ (a-base).toNat

structure Outside (e : Environment) (panel sp a : W) : Prop where
  privateMem : e.privateByte a = false
  stats : 44 ≤ (a-counterBase).toNat
  localSlot : avoids a sp 16 20
  outSlot : avoids a sp 296 308

structure Protected (e : Environment) (panel sp a : W) : Prop extends Outside e panel sp a where
  history : avoids a panel 392 427
  display : avoids a panel 1252 1296

private theorem unchanged_byte (a b k : W) (lo hi n : Nat)
    (outside : avoids a b lo hi) (small : hi ≤ 2^32)
    (above : lo ≤ k.toNat) (below : k.toNat+n ≤ hi) :
    ¬(a-(b+k)).toNat < n := by
  intro bad
  have eq : a-b = k+(a-(b+k)) := by
    have eq : k+(a-(b+k))+b = a := by
      rw [UInt32.add_comm k,UInt32.add_assoc,UInt32.add_comm k,UInt32.sub_add_cancel]
    exact (congrArg (· - b) eq).symm.trans (UInt32.add_sub_cancel _ _)
  unfold avoids at outside
  rw [eq,UInt32.toNat_add,Nat.mod_eq_of_lt (by omega)] at outside
  omega

variable {e : Environment} {panel sp a : W}

theorem change_keep (h : Protected e panel sp a) (event : Event) (ok : allowed event = true)
    (pc : W) (m : Bytes) : e.change panel sp pc m event a = m a := by
  cases event with
  | external dest =>
    have hh := h.history
    have out := h.outSlot
    unfold avoids at hh out
    simp only [Environment.change,h.privateMem,Bool.false_or,Bool.and_eq_true,
      Bool.or_eq_true,decide_eq_true_eq]
    apply ite_eq_right
    omega
  | panel k n =>
    simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [Environment.change,patch]
    apply ite_eq_right
    rcases ok with ⟨l,r⟩|⟨l,r⟩
    · exact unchanged_byte a panel k _ _ n h.history (by decide) l r
    · exact unchanged_byte a panel k _ _ n h.display (by decide) l r
  | stack k n =>
    simp only [allowed,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rw [Environment.change,patch,ite_eq_right
      (unchanged_byte a sp 16 _ _ 4 h.localSlot (by decide) (by decide) (by decide))]
  | stats k n =>
    rw [Environment.change,patch]
    exact ite_eq_right (unchanged_byte a counterBase k 0 44 n (.inr h.stats) (by decide)
      (Nat.zero_le _) (of_decide_eq_true ok))

theorem walk_keep (h : Protected e panel sp a) (m : Bytes) {t : Tree} (ok : safe t = true) :
    walk e panel sp t m a = m a := by
  induction t generalizing m with
  | finish => rfl
  | write pc event t ih =>
    obtain ⟨good,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact (ih _ rest).trans (change_keep h _ good pc m)
  | fork pc l r ih jh =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    rw [walk];split
    · exact ih _ left
    · exact jh _ right

theorem corridor_image (e : Environment) (panel sp : W) (m : Bytes) :
    ∃ n, graph.map (fun t => walk e panel sp t m) = some n ∧
      ∀ a, Protected e panel sp a → n a = m a := by
  obtain ⟨t,linked,ok,_⟩ := checked
  rw [linked]
  exact ⟨_,rfl,fun _ h => walk_keep h m ok⟩
end GlideRV.Bridge.Glue.Flow
