import rv32.glide.ListedRows
open P4
namespace GlideRV.Bridge.Glue.Flow.Listed
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def Exit (t : State) (off : Option Nat) := match off with
  | none => t.pc = noTarget.pc
  | some k => t.pc = judgeGate.pc ∧ regs t 20 = regs t 18+UInt32.ofNat k

def addressOf (i : Nat) := 416+40*i

theorem Stable.eq (h : Stable s t) : count t = count s ∧ selected t = selected s := by
  rw [count,count,selected,selected,h.same.1,h.same.2]
  exact ⟨rfl,rfl⟩

theorem loop (σ : Nat → W) (inst : Installed code) (left : Nat) {i : Nat}
    (map : Access p s) (cur : Cursor s i) (cap : (count s).toNat ≤ 12)
    (len : i+left = (count s).toNat) :
    ∃ t, Walk p σ code s t ∧ Stable s t ∧
      Exit t ((probe (view s) (selected s) i left).map addressOf) := by
  induction left generalizing s i with
  | zero => have := cur.remaining;omega
  | succ n ih =>
    obtain ⟨a,one,save,live,pc⟩ := read_row σ inst map cur cap
    rw [probe]
    by_cases hit : matchesRow s i
    · rw [ite_eq_left hit] at pc
      unfold matchesRow at hit
      rw [ite_eq_left hit]
      obtain ⟨b,two,stable,loc,ptr⟩ := found p σ inst pc live
      exact ⟨b,one.join two,save.join stable,loc,by rw [stable.data];exact ptr⟩
    · rw [ite_eq_right hit] at pc
      unfold matchesRow at hit
      rw [ite_eq_right hit]
      obtain ⟨b,two,stable,next⟩ := advance p σ inst pc live
      have fixed := save.join stable
      rw [save.eq.1] at next
      split at next
      · have eq : n = 0 := by omega
        subst n
        exact ⟨b,one.join two,fixed,next⟩
      · obtain ⟨u,path,ready,done⟩ := ih (map.move fixed.toFixed) next
          (by rw [fixed.eq.1];exact cap) (by rw [fixed.eq.1];omega)
        rw [fixed.same.1,fixed.eq.2] at done
        exact ⟨u,(one.join two).join path,fixed.join ready,done⟩

theorem find (σ : Nat → W) (inst : Installed code) (pc : s.pc = searchBlock.pc)
    (map : Access p s) (cap : (count s).toNat ≤ 12) :
    ∃ t, Walk p σ code s t ∧ Stable s t ∧
      Exit t ((findField (view s) (selected s)).map addressOf) := by
  obtain ⟨a,one,save,id,atA⟩ := start σ inst pc map
  unfold findField
  by_cases skip : selected s = 65535
  · rw [ite_eq_left skip] at atA
    rw [ite_eq_left (Or.inl skip)]
    exact ⟨a,one,save,atA⟩
  rw [ite_eq_right skip] at atA
  have small : ¬2147483648 ≤ (sizeWord (view s)).toNat := by unfold count at cap;omega
  rw [ite_eq_right (fun h => Or.elim h skip small)]
  obtain ⟨b,two,read,id',len,atB⟩ := size σ inst atA (map.move save.toFixed)
    (by rw [save.eq.1];exact cap)
  have stable := save.join read
  rw [save.eq.1] at atB
  change ∃ t, Walk p σ code s t ∧ Stable s t ∧
    Exit t ((probe (view s) (selected s) 0 (count s).toNat).map addressOf)
  split at atB
  · rename_i empty
    rw [empty];exact ⟨b,one.join two,stable,atB⟩
  · rename_i pos
    obtain ⟨c,three,keep,cur⟩ := begin_rows p σ inst atB
      (by rw [id',id,stable.eq.2]) (by rw [len,read.eq.1]) (by rw [stable.eq.1];omega)
    have all := stable.join keep
    obtain ⟨u,path,ready,done⟩ := loop σ inst (count s).toNat (map.move all.toFixed) cur
      (by rw [all.eq.1];exact cap) (by rw [all.eq.1,Nat.zero_add])
    rw [all.same.1,all.eq.2] at done
    exact ⟨u,((one.join two).join three).join path,all.join ready,done⟩

end GlideRV.Bridge.Glue.Flow.Listed
