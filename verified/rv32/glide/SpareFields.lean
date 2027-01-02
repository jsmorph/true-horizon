import rv32.glide.SpareReturnProof
open P4
namespace GlideRV.Bridge.Glue.Flow.SpareReturn
set_option maxHeartbeats 8000000
set_option maxRecDepth 35000

theorem patch_word_away (mem : Bytes) (ptr : W) (v : W) (off : W)
    (h : off = 0 ∨ off = 4 ∨ off = 12) :
    load32 (patch mem (ptr+8) v 1) (ptr+off) = load32 mem (ptr+off) := by
  have eq (j : W) (hj : j.toNat < 4) :
      patch mem (ptr+8) v 1 (ptr+(off+j)) = mem (ptr+(off+j)) := by
    unfold patch
    rw [delta]
    have apart : ¬ ((off+j)-8).toNat < 1 := by
      rcases h with rfl|rfl|rfl <;>
        simp only [UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat] <;> omega
    rw [ite_eq_right apart]
  have e := eq 0 (by decide)
  rw [UInt32.add_zero] at e
  simp only [load32,UInt32.add_assoc,e,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]

theorem field_positions (ptr : W) (room : ptr.toNat+16 ≤ 2^32) (k : W) (bound : k.toNat ≤ 12) :
    (ptr+k).toNat = ptr.toNat+k.toNat := by
  rw [UInt32.toNat_add,Nat.mod_eq_of_lt (by omega)]

theorem stored_fields (mem : Bytes) (ptr : W) (room : ptr.toNat+16 ≤ 2^32)
    (feet along ground word : W) :
    let scored := store32 mem (ptr+12) word
    let v : Flow.Values := ⟨feet,along,ground,0,mem⟩
    let out := Flow.saveSpare scored ptr v 0 4 8
    load32 out ptr = feet ∧ load32 out (ptr+4) = along ∧
      out (ptr+8) = ground.toUInt8 ∧ load32 out (ptr+12) = word := by
  dsimp only
  unfold Flow.saveSpare
  simp only [UInt32.add_zero]
  have a := field_positions ptr room 4 (by decide)
  have b := field_positions ptr room 12 (by decide)
  simp only [UInt32.reduceToNat] at a b
  have at0 : load32 (store32 (store32 (store32 mem (ptr+12) word) ptr feet) (ptr+4) along) ptr = feet := by
    have e := Dwell.load_other (p:=ptr+4) (q:=ptr) (by omega) (by omega) (by omega)
      (store32 (store32 mem (ptr+12) word) ptr feet) along
    exact e.trans (Dwell.load_same _ _ _)
  have at4 := Dwell.load_same (store32 (store32 mem (ptr+12) word) ptr feet) (ptr+4) along
  have at12 : load32 (store32 (store32 (store32 mem (ptr+12) word) ptr feet) (ptr+4) along) (ptr+12) = word := by
    have e := Dwell.load_other (p:=ptr+4) (q:=ptr+12) (by omega) (by omega) (by omega)
      (store32 (store32 mem (ptr+12) word) ptr feet) along
    have f := Dwell.load_other (p:=ptr) (q:=ptr+12) (by omega) (by omega) (by omega)
      (store32 mem (ptr+12) word) feet
    exact e.trans (f.trans (Dwell.load_same _ _ _))
  refine ⟨?_,?_,?_,?_⟩
  · have e := patch_word_away (store32 (store32 (store32 mem (ptr+12) word) ptr feet) (ptr+4) along)
      ptr ground 0 (Or.inl rfl)
    rw [UInt32.add_zero] at e
    exact e.trans at0
  · exact (patch_word_away _ ptr ground 4 (Or.inr (Or.inl rfl))).trans at4
  · simp only [patch,UInt32.sub_self,UInt32.reduceToNat,UInt32.reduceMul,UInt32.shiftRight_zero,ite_eq_left (by decide : (0:Nat)<1)]
  · exact (patch_word_away _ ptr ground 12 (Or.inr (Or.inr rfl))).trans at12

structure Fields (t : M) (ptr feet along ground codeWord : W) : Prop where
  returnedPtr : t.cpu.x 10 = ptr
  feet : load32 t.cpu.mem ptr = feet
  along : load32 t.cpu.mem (ptr+4) = along
  ground : t.cpu.mem (ptr+8) = ground.toUInt8
  score : load32 t.cpu.mem (ptr+12) = codeWord

theorem field_result {m t u : M} {word feet distance ground : W}
    (r : WorkerScore.Result m t word feet distance ground)
    (e : Done t u) (room : (m.cpu.x 9).toNat+16 ≤ 2^32) :
    Fields u (m.cpu.x 9) feet distance ground word := by
  have mem := e.mem
  unfold memory values at mem
  rw [r.memory,r.owner,r.feet,r.distance,r.ground] at mem
  have fields := stored_fields m.cpu.mem (m.cpu.x 9) room feet distance ground word
  dsimp only at fields
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [e.regs 10]
    exact r.owner
  · rw [mem];exact fields.1
  · rw [mem];exact fields.2.1
  · rw [mem];exact fields.2.2.1
  · rw [mem];exact fields.2.2.2

end GlideRV.Bridge.Glue.Flow.SpareReturn
