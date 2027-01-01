import rv32.glide.Scatter
import rv32.glide.Relay
open P4
namespace GlideRV.Bridge.Glue.Work
set_option maxHeartbeats 2400000
set_option maxRecDepth 7600

-- Name the bytes present at post entry, independent of how many more
-- fields or radials were completed since this return from judge.
def capture (m : Bytes) : Bytes := fun i => m (slot (load32 m array) (load32 m back)+i)

theorem unchanged (m : Bytes) : replaceSlot m (capture m) = m := by
  funext x
  simp only [replaceSlot,capture]
  rw [UInt32.add_comm (slot _ _) _,UInt32.sub_add_cancel,ite_self]

theorem captured (m : Bytes) (i : W) :
    load32 (capture m) i = load32 m (slot (load32 m array) (load32 m back)+i) := by
  simp only [load32,capture,UInt32.add_assoc]

variable {p : Platform} {σ : Nat → W} {code : Code} {s t : State} {m : Bytes} {f : Bool} {stop : W}

-- An intervening sweep may update the count, other rows or anything
-- outside this record. Require only this record to survive until post.
structure Remains (s t : State) (f : Bool) (m : Bytes) : Prop where
  owner : slot (load32 m array) (load32 m back) = regs s 8
  same : ∀ i, i < 10 → load32 m (dst s f i) = load32 t.mem (dst s f i)

theorem destination (h : Ranges p s false) (run : Stored p σ code s t false stop)
    (still : Remains s t false m) : load32 (capture m) (920+24) = word s false 6 := by
  rw [captured,still.owner]
  exact (still.same 6 (by decide)).trans ((run.result h).2.1 6 (by decide))

theorem listed (h : Ranges p s true) (run : Stored p σ code s t true stop)
    (still : Remains s t true m) :
    field (capture m) (count s).toNat =
      ⟨word s true 0,word s true 6,word s true 8,word s true 9⟩ := by
  have get (i : Nat) (hi : i < 10) :
      load32 (capture m) (412+UInt32.ofNat (40*(count s).toNat)+UInt32.ofNat (4+4*i)) =
        word s true i := by
    rw [captured,still.owner]
    have addr : regs s 8 + (412+UInt32.ofNat (40*(count s).toNat)+UInt32.ofNat (4+4*i)) =
        dst s true i := by
      have room := h.room
      have n := h.available rfl
      apply UInt32.toNat_inj.mp
      rw [position h i hi]
      have nat (k : Nat) : (UInt32.ofNat k).toNat = k % 2^32 := rfl
      simp only [offset,ite_true,UInt32.toNat_add,UInt32.reduceToNat,nat]
      rw [Nat.mod_eq_of_lt (show 40*(count s).toNat < 2^32 by omega),
          Nat.mod_eq_of_lt (show 412+40*(count s).toNat < 2^32 by omega),
          Nat.mod_eq_of_lt (show 4+4*i < 2^32 by omega),
          Nat.mod_eq_of_lt (show 412+40*(count s).toNat+(4+4*i) < 2^32 by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega
    rw [addr,still.same i hi]
    exact (run.result h).2.1 i hi
  simp only [field]
  congr 1
  · exact get 0 (by decide)
  · exact get 6 (by decide)
  · exact get 8 (by decide)
  · exact get 9 (by decide)

theorem listed_member (h : Ranges p s true) (run : Stored p σ code s t true stop)
    (still : Remains s t true m)
    (n : (count s).toNat < (load32 m (countAt s)).toNat)
    (bound : (load32 m (countAt s)).toNat ≤ 12) :
    (fields (capture m))[(count s).toNat]? =
      some ⟨word s true 0,word s true 6,word s true 8,word s true 9⟩ := by
  have fits : (count s).toNat < length (capture m) := by
    rw [length,sizeWord,captured,still.owner]
    unfold countAt at bound
    rw [ite_eq_left bound]
    exact n
  simp only [fields,List.getElem?_map,List.getElem?_eq_getElem (show (count s).toNat <
      (List.range (length (capture m))).length by simpa using fits),List.getElem_range,
      Option.map_some,listed h run still]

-- Specialize the schedule to a post whose input memory already holds
-- the actual worker result. No replacement before take. Later posts are
-- permitted while the UI holds the result.
theorem at_post (σ : Nat → W) (reader : Consumer p code)
    {base : W} {b : Channel.Box Bytes} (a : Region base) (ok : Channel.Safe b)
    {worker : Bool} (w : Producer p code s worker) (c : Control s.mem b base)
    (index : regs s 11 = load32 s.mem back)
    (r : State) (pc : r.pc = Reader.site.pc-8) (global : regs r 3 = gp) :
    ∃ t v, Path p σ code s t ∧ t.pc = (postSite worker).pc + (if worker then 16 else 8) ∧
      Path p σ code {r with mem := t.mem} v ∧ v.pc = Reader.site.pc+42 ∧
      Held v.mem (Channel.taken (Channel.sent b (capture s.mem))) (capture s.mem) ∧
      ∀ js : List Job, (∀ j ∈ js, Producer p code j.atCall j.worker) →
        ∃ n, Writes p σ code v.mem js n ∧ ∀ u : State, Kept v.mem {u with mem := n} := by
  let first : Job := ⟨worker,s,capture s.mem⟩
  have entry : first.entry s.mem = s := by
    unfold Job.entry
    simp only [first,unchanged,←index]
    have keep : s.setX 11 (regs s 11) = s := by
      simp [P4.State.setX,regs,P4.State.x,reg,P4.field]
      congr 1
      funext i
      split
      · congr 1; apply Fin.ext; simp; omega
      · rfl
    rw [keep]
  obtain ⟨t,u,n,v,path,stop,poll,_,_,steps,_,take,done,control,addr,held⟩ :=
    relay_image σ reader a ok c r pc global first w [] (by simp)
  cases steps
  rw [entry] at path
  refine ⟨t,v,path,stop,poll.join take,done,held,?_⟩
  intro js inputs
  obtain ⟨n,later,_,stable⟩ := retain_image σ reader a held.safe control addr js inputs
  exact ⟨n,later,stable⟩
end GlideRV.Bridge.Glue.Work
