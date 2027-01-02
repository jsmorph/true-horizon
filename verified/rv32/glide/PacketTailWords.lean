import rv32.glide.PacketTailProof
open P4
namespace GlideRV.Bridge.Glue.Flow.PacketTail
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000

def wordAt (base : W) (i : Nat) := base+UInt32.ofNat (4*i)

theorem wordPosition (base : W) (room : base.toNat+44 ≤ 2^32) (i : Nat) (bound : i < 11) :
    (wordAt base i).toNat = base.toNat+4*i := by
  simp only [wordAt,UInt32.toNat_add,UInt32.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

def value (first : W) (i : Nat) : List (Nat × W) → W
  | [] => first
  | (j,v)::xs => value (if i=j then v else first) i xs

theorem written_read (base : W) (mem : Bytes) (room : base.toNat+44 ≤ 2^32)
    (i : Nat) (bound : i < 11) (xs : List (Nat × W))
    (valid : ∀ row, row ∈ xs → row.1 < 11) :
    load32 (written base mem xs) (wordAt base i) = value (load32 mem (wordAt base i)) i xs := by
  induction xs generalizing mem with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨j,v⟩ := row
    have jb := valid (j,v) (by simp)
    rw [written,value,ih _ (fun row h => valid row (by simp [h]))]
    by_cases same : i = j
    · subst j
      rw [ite_eq_left rfl]
      have eq : load32 (store32 mem (wordAt base i) v) (wordAt base i) = v := Dwell.load_same _ _ _
      exact congrArg (fun z => value z i xs) eq
    · rw [ite_eq_right same]
      have a := wordPosition base room i bound
      have b := wordPosition base room j jb
      have eq : load32 (store32 mem (wordAt base j) v) (wordAt base i) = load32 mem (wordAt base i) :=
        Dwell.load_other (p:=wordAt base j) (q:=wordAt base i) (by omega) (by omega) (by omega) _ _
      exact congrArg (fun z => value z i xs) eq

-- A requirement written in index order rather than execution order.
def expected (m : M) (i : Nat) : W :=
  match i with
  | 3 => m.fp.reg 10
  | 4 => m.fp.reg 8
  | 5 => m.fp.reg 20
  | 6 => m.fp.reg 18
  | 7 => m.fp.reg 22
  | 8 => m.fp.reg 19
  | 9 => Clamp.pick true (m.fp.reg 21) (m.fp.reg 8)
  | 10 => leWord (m.fp.reg 8) (m.fp.reg 21)
  | _ => load32 m.cpu.mem (wordAt (m.cpu.x 8) i)

theorem packet_word (m : M) (room : (m.cpu.x 8).toNat+44 ≤ 2^32) (i : Nat) (bound : i < 11) :
    load32 (packetMemory m) (wordAt (m.cpu.x 8) i) = expected m i := by
  unfold packetMemory
  have valid : ∀ row, row ∈ writes m → row.1 < 11 := by
    intro row h
    simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  rw [written_read _ _ room i bound _ valid]
  have all : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases all with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [writes,value,expected]

theorem outside (base : W) (mem : Bytes) (xs : List (Nat × W)) (a : W)
    (valid : ∀ row, row ∈ xs → row.1 < 11) (far : 44 ≤ (a-base).toNat) :
    written base mem xs a = mem a := by
  induction xs generalizing mem with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨j,v⟩ := row
    have jb := valid (j,v) (by simp)
    rw [written,ih _ (fun row h => valid row (by simp [h]))]
    rw [store32]
    have eq : a-(base+UInt32.ofNat (4*j)) = a-base-UInt32.ofNat (4*j) := by
      rw [← UInt32.toBitVec_inj]
      simp only [UInt32.toBitVec_sub,UInt32.toBitVec_add]
      bv_omega
    rw [eq]
    have notIn : ¬ a-base-UInt32.ofNat (4*j) < 4 := by
      rw [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.toNat_ofNat']
      change ¬ (2^32 - (4*j)%2^32 + (a-base).toNat) % 2^32 < 4
      rw [Nat.mod_eq_of_lt (show 4*j < 2^32 by omega)]
      have h : 4*j ≤ (a-base).toNat := by omega
      have h2 := UInt32.toNat_lt (a-base)
      have eq2 : (2^32 - 4*j + (a-base).toNat) % 2^32 = (a-base).toNat - 4*j := by omega
      rw [eq2]
      omega
    rw [ite_eq_right notIn]

end GlideRV.Bridge.Glue.Flow.PacketTail
