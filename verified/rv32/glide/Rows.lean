import rv32.glide.Packet
open P4
namespace GlideRV.Bridge.Fill
set_option maxHeartbeats 5400000
set_option maxRecDepth 5400

variable {p : Platform} {σ : Nat → W} {code : Code} {s : State}

local macro "safe" : term => `(by exact of_decide_eq_true rfl)

theorem row_image {i k : Nat} {n mine prior : W} {m : Regs}
    (inc : Installed code) (program : Rank.Installed code) (l : Layout (context p σ code s))
    (x : Row) (got : Packed (context p σ code s) i x) (hi : i < 12) (ne : UInt32.ofNat i ≠ n)
    (h : At (context p σ code s) (pc+136) k (live (context p σ code s) n i mine prior) m) :
    let c := context p σ code s
    ∃ (cell : Cell) (w : Regs) (k' : Nat), Classified c x cell ∧
      At c (pc+136) k' (live c n (i+1) (pick mine i cell (regs s 13)) (pick prior i cell (regs s 14))) w ∧
      agreed (store m i cell) w := by
  let c := context p σ code s
  have q35 := h.branch 23 22 (UInt32.ofNat i) n (pc+140) (d34 inc) (by decide) rfl rfl
    (by rw [ite_eq_right ne];rfl)
  have q36 := q35.alu .addi 23 23 0 1 (UInt32.ofNat i) 0 (d35 inc) (by decide) rfl rfl
  have q37 := q36.alu .addi 9 9 0 4 (dest c i) 0 (d36 inc) (by decide) rfl rfl
  have q38 := q37.source 24 18 4 (cursor c i) x.airport (d37 inc) (by decide) rfl got.id
  have q39 := q38.source 25 18 28 (cursor c i) x.score (d38 inc) (by decide) rfl got.score
  have q40 := q39.source 11 18 36 (cursor c i) x.surface (d39 inc) (by decide) rfl got.surface
  have q41 := q40.source 12 18 40 (cursor c i) x.length (d40 inc) (by decide) rfl got.length
  have q42 := q41.alu .addi 18 18 0 40 (cursor c i) 0 (d41 inc) (by decide) rfl rfl
  have q43 := q42.alu .lui 5 0 0 16 0 0 (d42 inc) (by decide) rfl rfl
  have q44 := q43.alu .addi 5 5 0 4095 65536 0 (d43 inc) (by decide) rfl rfl
  have q45 := q44.alu .sltu 5 24 5 0 x.airport 65535 (d44 inc) (by decide) rfl rfl
  have q46 := q45.alu .sub 6 24 19 0 x.airport (regs s 12) (d45 inc) (by decide) rfl rfl
  have q47 := q46.alu .sltu 6 0 6 0 0 (x.airport-regs s 12) (d46 inc) (by decide) rfl rfl
  have q48 := q47.alu .band 5 5 6 0 (bit x.airport 65535) (bit 0 (x.airport-regs s 12)) (d47 inc) (by decide) rfl rfl
  have q49 := q48.alu .lui 6 0 0 444336 0 0 (d48 inc) (by decide) rfl rfl
  have q50 := q49.alu .addi 6 6 0 3841 1820000256 0 (d49 inc) (by decide) rfl rfl
  have q51 := q50.alu .sub 6 25 6 0 x.score 1820000001 (d50 inc) (by decide) rfl rfl
  have q52 := q51.alu .lui 7 0 0 141602 0 0 (d51 inc) (by decide) rfl rfl
  have q53 := q52.alu .addi 7 7 0 2304 580001792 0 (d52 inc) (by decide) rfl rfl
  have q54 := q53.alu .sltu 6 6 7 0 (x.score-1820000001) 580000000 (d53 inc) (by decide) rfl rfl
  have q55 := q54.alu .band 5 5 6 0 (bit x.airport 65535 &&& bit 0 (x.airport-regs s 12)) (bit (x.score-1820000001) 580000000) (d54 inc) (by decide) rfl rfl
  have q56 := q55.alu .sltiu 6 11 0 3 x.surface 0 (d55 inc) (by decide) rfl rfl
  have q57 := q56.alu .band 5 5 6 0 (bit x.airport 65535 &&& bit 0 (x.airport-regs s 12) &&& bit (x.score-1820000001) 580000000) (bit x.surface 3) (d56 inc) (by decide) rfl rfl
  have q58 := q57.alu .sltiu 6 12 0 4 x.length 0 (d57 inc) (by decide) rfl rfl
  have q59 := q58.alu .band 5 5 6 0 (bit x.airport 65535 &&& bit 0 (x.airport-regs s 12) &&& bit (x.score-1820000001) 580000000 &&& bit x.surface 3) (bit x.length 4) (d58 inc) (by decide) rfl rfl
  by_cases ok : Allowed (regs s 12) x
  · have q60 := q59.branch 5 0 (gate (regs s 12) x) 0 (pc+240) (d59 inc) (by decide) rfl rfl
      (by rw [ite_eq_right (by rw [gate_rule,ite_eq_left ok];decide)];rfl)
    have q61 := q60.alu .sub 5 24 20 0 x.airport (regs s 13) (d60 inc) (by decide) rfl rfl
    have q62 := q61.alu .sltiu 5 5 0 1 (x.airport-regs s 13) 0 (d61 inc) (by decide) rfl rfl
    have q63 := q62.alu .sub 6 23 26 0 (UInt32.ofNat i+1) mine (d62 inc) (by decide) rfl rfl
    have q64 := q63.alu .mul 6 6 5 0 (UInt32.ofNat i+1-mine) (fav x.airport (regs s 13)) (d63 inc) (by decide) rfl rfl
    have q65 := q64.alu .add 26 26 6 0 mine ((UInt32.ofNat i+1-mine)*fav x.airport (regs s 13)) (d64 inc) (by decide) rfl rfl
    have q66 := q65.alu .sub 6 24 21 0 x.airport (regs s 14) (d65 inc) (by decide) rfl rfl
    have q67 := q66.alu .sltiu 6 6 0 1 (x.airport-regs s 14) 0 (d66 inc) (by decide) rfl rfl
    have q68 := q67.alu .sub 7 23 27 0 (UInt32.ofNat i+1) prior (d67 inc) (by decide) rfl rfl
    have q69 := q68.alu .mul 7 7 6 0 (UInt32.ofNat i+1-prior) (fav x.airport (regs s 14)) (d68 inc) (by decide) rfl rfl
    have q70 := q69.alu .add 27 27 7 0 prior ((UInt32.ofNat i+1-prior)*fav x.airport (regs s 14)) (d69 inc) (by decide) rfl rfl
    have q71 := q70.write l 2 25 0 78 (stack s) x.score (d70 inc) safe rfl rfl
      (by simp [stack,Context.slot,UInt32.add_assoc] <;> rfl)
    have q72 := q71.write l 2 11 4 79 (stack s) x.surface (d71 inc) safe rfl rfl
      (by simp [stack,Context.slot,UInt32.add_assoc] <;> rfl)
    have q73 := q72.write l 2 12 8 80 (stack s) x.length (d72 inc) safe rfl rfl
      (by simp [stack,Context.slot,UInt32.add_assoc] <;> rfl)
    have q74 := q73.write l 2 5 12 81 (stack s) (fav x.airport (regs s 13)) (d73 inc) safe rfl rfl
      (by simp [stack,Context.slot,UInt32.add_assoc] <;> rfl)
    have q75 := q74.alu .addi 10 2 0 0 (stack s) 0 (d74 inc) (by decide) rfl rfl
    obtain ⟨y,q76,same,⟨inv⟩⟩ := rank_call inc program l q75 rfl rfl
    have q77 := q76.read l 5 2 16 82 (stack s) (d76 inc) safe rfl
      (by simp [stack,Context.slot,UInt32.add_assoc] <;> rfl)
    have q78 := q77.read l 6 2 20 83 (stack s) (d77 inc) safe rfl
      (by simp [stack,Context.slot,UInt32.add_assoc] <;> rfl)
    have q79 := q78.write l 9 5 20 (6+i) (dest c i+4) (y 82) (d78 inc)
      ⟨by decide,by decide,show 6+i<98 by omega⟩ rfl rfl
      (address (p:=p) (σ:=σ) (code:=code) (s:=s) i 5 hi (by decide))
    have q80 := q79.write l 9 24 72 (19+i) (dest c i+4) x.airport (d79 inc)
      ⟨by decide,by decide,show 19+i<98 by omega⟩ rfl rfl
      (address (p:=p) (σ:=σ) (code:=code) (s:=s) i 18 hi (by decide))
    have q81 := q80.write l 9 25 144 (37+i) (dest c i+4) x.score (d80 inc)
      ⟨by decide,by decide,show 37+i<98 by omega⟩ rfl rfl
      (address (p:=p) (σ:=σ) (code:=code) (s:=s) i 36 hi (by decide))
    have q82 := q81.write l 9 6 244 (62+i) (dest c i+4) (y 83) (d81 inc)
      ⟨by decide,by decide,show 62+i<98 by omega⟩ rfl rfl
      (address (p:=p) (σ:=σ) (code:=code) (s:=s) i 61 hi (by decide))
    have back := q82.back (pc+136) (d82 inc) (by decide)
    let cell : Cell := ⟨y 82,x.airport,x.score,y 83⟩
    refine ⟨cell,_,_,.used ok inv,head back ?_,store_agreed ?_ i cell⟩
    · have nz : x.airport ≠ 65535 := by
        intro e
        have b := ok.1
        rw [e] at b
        exact (by decide : ¬ (65535 : W).toNat < 65535) b
      have keep (u id : W) : u+(UInt32.ofNat i+1-u)*fav x.airport id = pick u i cell id := by
        rw [index_rule,(bump c i).2.2]
        simp [pick,cell,nz]
      exact ⟨rfl,rfl,rfl,rfl,rfl,congrArg some (bump c i).1,congrArg some (bump c i).2.1,
        rfl,rfl,rfl,rfl,congrArg some (bump c i).2.2,congrArg some (keep _ _),congrArg some (keep _ _)⟩
    · intro j hj
      rw [same j hj]
      simp only [save]
      repeat' first | rfl | rw [ite_eq_right (by omega)]
  · have q83 := q59.branch 5 0 (gate (regs s 12) x) 0 (pc+332) (d59 inc) (by decide) rfl rfl
      (by rw [ite_eq_left (by rw [gate_rule,ite_eq_right ok])];rfl)
    have q84 := q83.write l 9 0 20 (6+i) (dest c i+4) 0 (d83 inc)
      ⟨by decide,by decide,show 6+i<98 by omega⟩ rfl rfl
      (address (p:=p) (σ:=σ) (code:=code) (s:=s) i 5 hi (by decide))
    have q85 := q84.alu .lui 5 0 0 16 0 0 (d84 inc) (by decide) rfl rfl
    have q86 := q85.alu .addi 5 5 0 4095 65536 0 (d85 inc) (by decide) rfl rfl
    have q87 := q86.write l 9 5 72 (19+i) (dest c i+4) 65535 (d86 inc)
      ⟨by decide,by decide,show 19+i<98 by omega⟩ rfl rfl
      (address (p:=p) (σ:=σ) (code:=code) (s:=s) i 18 hi (by decide))
    have q88 := q87.write l 9 0 144 (37+i) (dest c i+4) 0 (d87 inc)
      ⟨by decide,by decide,show 37+i<98 by omega⟩ rfl rfl
      (address (p:=p) (σ:=σ) (code:=code) (s:=s) i 36 hi (by decide))
    have q89 := q88.write l 9 0 244 (62+i) (dest c i+4) 0 (d88 inc)
      ⟨by decide,by decide,show 62+i<98 by omega⟩ rfl rfl
      (address (p:=p) (σ:=σ) (code:=code) (s:=s) i 61 hi (by decide))
    have back := q89.back (pc+136) (d89 inc) (by decide)
    refine ⟨blank,_,_,.omitted ok,head back ?_,fun _ _ => rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,congrArg some (bump c i).1,congrArg some (bump c i).2.1,
      rfl,rfl,rfl,rfl,congrArg some (bump c i).2.2,rfl,rfl⟩

end GlideRV.Bridge.Fill
