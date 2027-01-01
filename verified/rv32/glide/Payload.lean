import rv32.glide.Receive
import rv32.glide.BallotGate
open P4 GlideRV.Channel
namespace GlideRV.Bridge.Glue
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200

-- A complete Result object in the layout used by this application.
def sizeWord (r : Bytes) := load32 r 412
def field (r : Bytes) (i : Nat) : Fill.Row :=
  let pos := (412 : W) + UInt32.ofNat (40*i)
  ⟨load32 r (pos+4),load32 r (pos+28),load32 r (pos+36),load32 r (pos+40)⟩
def length (r : Bytes) := if (sizeWord r).toNat ≤ 12 then (sizeWord r).toNat else 0
def fields (r : Bytes) := (List.range (length r)).map (field r)

theorem bounded (r : Bytes) : length r ≤ 12 := by unfold length;split <;> omega

-- Separate byte retention from mapped, non-device, nonaliasing addresses.
structure Snapshot (c : Context) (base : W) (r : Bytes) : Prop where
  bytes : ∀ i : W, i.toNat < 960 → c.entry.mem (base+i) = r i
  normal : ∀ i : Nat, i % 4 = 0 → i+4 ≤ 960 →
    let a := base + UInt32.ofNat i
    Stream.Readable c.p a ∧ ∀ k : W, k < 4 → ∀ j, j < c.size → ¬a+k-c.slot j < 4

variable {c : Context} {base : W} {r : Bytes}
theorem Snapshot.source (h : Snapshot c base r) (i : Nat) (al : i%4 = 0) (fit : i+4 ≤ 960) :
    Source c (base+UInt32.ofNat i) (load32 r (UInt32.ofNat i)) := by
  obtain ⟨⟨a,b,d⟩,e⟩ := h.normal i al fit
  refine ⟨a,b,d,e,?_⟩
  have ok : (UInt32.ofNat i).toNat = i := by
    simp only [UInt32.toNat_ofNat',Nat.mod_eq_of_lt (show i < 2^32 by omega)]
  rw [load32,load32,UInt32.add_assoc,UInt32.add_assoc,UInt32.add_assoc]
  have small (k : W) (hk : k < 4) : (UInt32.ofNat i+k).toNat < 960 := by
    simp only [UInt32.toNat_add,ok,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat] at hk ⊢
    omega
  rw [h.bytes _ (by omega),h.bytes _ (small 1 (by decide)),h.bytes _ (small 2 (by decide)),
    h.bytes _ (small 3 (by decide))]

theorem Snapshot.published (h : Snapshot c base r) (ptr : regs c.entry 11 = base+412) :
    Fill.Published c (sizeWord r) (fields r) := by
  refine ⟨?_,?_,?_⟩
  · rw [ptr,UInt32.add_zero];exact h.source 412 (by decide) (by decide)
  · simp [fields,length]
  · intro i x atX
    have value : i < length r ∧ field r i = x := by
      simp only [fields,List.getElem?_map,Option.map_eq_some_iff,List.getElem?_eq_some_iff,
        List.length_range,List.getElem_range] at atX
      obtain ⟨j,⟨lt,rfl⟩,eq⟩ := atX
      exact ⟨lt,eq⟩
    obtain ⟨lt,rfl⟩ := value
    have bound := bounded r
    have get (n : Nat) (ok : n = 4 ∨ n = 28 ∨ n = 36 ∨ n = 40) :
        Source c (Fill.cursor c i+UInt32.ofNat n)
          (load32 r (412+UInt32.ofNat (40*i)+UInt32.ofNat n)) := by
      have a := h.source (412+40*i+n) (by omega) (by omega)
      rw [UInt32.ofNat_add,UInt32.ofNat_add,← UInt32.add_assoc base,← UInt32.add_assoc base] at a
      rw [Fill.cursor,ptr]
      exact a
    exact ⟨get 4 (by decide),get 28 (by decide),get 36 (by decide),get 40 (by decide)⟩

theorem Snapshot.watched (h : Snapshot c base r) (off : Nat)
    (whereFrom : off = 920 ∨ ∃ i : Nat, i < length r ∧ off = 416+40*i)
    (ptr : regs c.entry 11 = base + UInt32.ofNat off) :
    Source c (regs c.entry 11+24) (load32 r (UInt32.ofNat off+24)) := by
  have le : off ≤ 920 ∧ off%4 = 0 := by
    have := bounded r
    rcases whereFrom with h|⟨i,hi,h⟩ <;> omega
  have a := h.source (off+24) (by omega) (by omega)
  rw [UInt32.ofNat_add,←UInt32.add_assoc] at a
  rw [ptr]
  exact a

-- From raw bytes at the selected pointer to the linked chooser's decision.
-- No count, field, priority, ballot slot or machine output is supplied.
theorem payload_image (p : Platform) (σ : Nat → W) (code : Code) (s : State)
    (f : Bool) (ptr : W) (r : Bytes)
    (win : Loaded (gate f) code) (inc : Fill.Installed code) (rank : Rank.Installed code)
    (pc : s.pc = (gate f).post.pc) (base : s.x (owner f) = regs s 10)
    (member : s.x 27 + sext 12 (displacement f).val = regs s 10 + 248)
    (source : regs s 11 = ptr+412)
    (layout : Layout (Fill.context p σ code (entered (gate f).post s)))
    (snap : Snapshot (Fill.context p σ code (entered (gate f).post s)) ptr r)
    (apart : ∀ u, regs u 10 = regs s 10 → regs u 11 = regs s 10+248 → regs u 2 = regs s 2 →
        Fill.Clearance (Choose.context p σ code u))
    (selected : Choose.Installed code)
    (table : ∀ u, regs u 10 = regs s 10 → regs u 2 = regs s 2 → Layout (Choose.context p σ code u)) :
    ∃ ys os u, Ballot p σ code (gate f) s (fields r) ys os u ∧
    ∃ (q : Choose.Record (Choose.context p σ code u).input (ys.map Fill.Cell.key)) (t : State),
      Path p σ code s t ∧ Choose.Returned (Choose.context p σ code u)
        (Choose.steps (ys.map Fill.Cell.key).length) q t ∧
      Choose.Decision (Choose.context p σ code u).input q os := by
  obtain ⟨ys,os,u,b⟩ := ballot_image p σ code s f win inc rank pc base member layout _ _
    (snap.published source) apart
  exact ⟨ys,os,u,b,b.decision selected (table u b.base b.sp)⟩
end GlideRV.Bridge.Glue
