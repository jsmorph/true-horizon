import rv32.glide.GuardTest
open P4
namespace GlideRV.Bridge.Glue.Flow.Guard
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {f : FP}

theorem lw {d : Fin 32} {k : Fin 4096} {loc pc : W}
    (inst : Installed code) (pos : s.pc = pc)
    (op : (pc,Op'.plain (.full (.lw d 20 k))) ∈ schedule)
    (addr : s.x 20 + sext 12 k.val = loc) (read : Stream.Readable p loc) :
    Steps p σ code ⟨s,f⟩ ⟨next s d (load32 s.mem loc),f⟩ 1 := by
  apply step inst pos op
  rw [effect,Geo.executeI,exec,addr,loadWord,ite_eq_right (fun ne => ne read.1),ite_eq_right
    (show ¬p.device _ = true from by rw [read.2.1];decide),ite_eq_left read.2.2]
  rfl

def ReadTen (p : Platform) (s : State) :=
  ∀ i : Nat, i < 10 → Stream.Readable p (regs s 20+UInt32.ofNat (4*i))

def loaded (s : State) :=
  let a1 := next s 14 (load32 s.mem (regs s 20+0))
  let a2 := next a1 13 (load32 s.mem (regs s 20+4))
  let a3 := next a2 12 (load32 s.mem (regs s 20+8))
  let a4 := next a3 31 (load32 s.mem (regs s 20+12))
  let a5 := next a4 30 (load32 s.mem (regs s 20+16))
  let a6 := next a5 29 (load32 s.mem (regs s 20+20))
  let a7 := next a6 28 (load32 s.mem (regs s 20+24))
  let a8 := next a7 17 (load32 s.mem (regs s 20+28))
  let a9 := next a8 16 (load32 s.mem (regs s 20+32))
  let a10 := next a9 10 (load32 s.mem (regs s 20+36))
  a10

theorem copy (σ : Nat → W) (f : FP) (inst : Installed code)
    (pc : s.pc = 0x40104104) (read : ReadTen p s) :
    Steps p σ code ⟨s,f⟩ ⟨loaded s,f⟩ 10 ∧ (loaded s).pc = readPC false ∧
      Listed.Stable s (loaded s) ∧ regs (loaded s) 20 = regs s 20 := by
  let a1 := next s 14 (load32 s.mem (regs s 20+0))
  have h1 : Steps p σ code ⟨s,f⟩ ⟨a1,f⟩ 1 :=
    lw (d:=14) (k:=0) (pc:=0x40104104) inst pc
      (by decide +kernel) rfl (read 0 (by decide))
  let a2 := next a1 13 (load32 s.mem (regs s 20+4))
  have h2 : Steps p σ code ⟨a1,f⟩ ⟨a2,f⟩ 1 :=
    lw (d:=13) (k:=4) (pc:=0x40104108) inst (by change s.pc+4 = _;rw [pc];rfl)
      (by decide +kernel) rfl (read 1 (by decide))
  let a3 := next a2 12 (load32 s.mem (regs s 20+8))
  have h3 : Steps p σ code ⟨a2,f⟩ ⟨a3,f⟩ 1 :=
    lw (d:=12) (k:=8) (pc:=0x4010410c) inst (by change s.pc+4+4 = _;rw [pc];rfl)
      (by decide +kernel) rfl (read 2 (by decide))
  let a4 := next a3 31 (load32 s.mem (regs s 20+12))
  have h4 : Steps p σ code ⟨a3,f⟩ ⟨a4,f⟩ 1 :=
    lw (d:=31) (k:=12) (pc:=0x40104110) inst (by change s.pc+4+4+4 = _;rw [pc];rfl)
      (by decide +kernel) rfl (read 3 (by decide))
  let a5 := next a4 30 (load32 s.mem (regs s 20+16))
  have h5 : Steps p σ code ⟨a4,f⟩ ⟨a5,f⟩ 1 :=
    lw (d:=30) (k:=16) (pc:=0x40104114) inst (by change s.pc+4+4+4+4 = _;rw [pc];rfl)
      (by decide +kernel) rfl (read 4 (by decide))
  let a6 := next a5 29 (load32 s.mem (regs s 20+20))
  have h6 : Steps p σ code ⟨a5,f⟩ ⟨a6,f⟩ 1 :=
    lw (d:=29) (k:=20) (pc:=0x40104118) inst (by change s.pc+4+4+4+4+4 = _;rw [pc];rfl)
      (by decide +kernel) rfl (read 5 (by decide))
  let a7 := next a6 28 (load32 s.mem (regs s 20+24))
  have h7 : Steps p σ code ⟨a6,f⟩ ⟨a7,f⟩ 1 :=
    lw (d:=28) (k:=24) (pc:=0x4010411c) inst (by change s.pc+4+4+4+4+4+4 = _;rw [pc];rfl)
      (by decide +kernel) rfl (read 6 (by decide))
  let a8 := next a7 17 (load32 s.mem (regs s 20+28))
  have h8 : Steps p σ code ⟨a7,f⟩ ⟨a8,f⟩ 1 :=
    lw (d:=17) (k:=28) (pc:=0x40104120) inst (by change s.pc+4+4+4+4+4+4+4 = _;rw [pc];rfl)
      (by decide +kernel) rfl (read 7 (by decide))
  let a9 := next a8 16 (load32 s.mem (regs s 20+32))
  have h9 : Steps p σ code ⟨a8,f⟩ ⟨a9,f⟩ 1 :=
    lw (d:=16) (k:=32) (pc:=0x40104124) inst (by change s.pc+4+4+4+4+4+4+4+4 = _;rw [pc];rfl)
      (by decide +kernel) rfl (read 8 (by decide))
  let a10 := next a9 10 (load32 s.mem (regs s 20+36))
  have h10 : Steps p σ code ⟨a9,f⟩ ⟨a10,f⟩ 1 :=
    lw (d:=10) (k:=36) (pc:=0x40104128) inst (by change s.pc+4+4+4+4+4+4+4+4+4 = _;rw [pc];rfl)
      (by decide +kernel) rfl (read 9 (by decide))
  refine ⟨((((((((h1.join h2).join h3).join h4).join h5).join h6).join h7).join h8).join h9).join h10,?_,
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩
  change s.pc+4+4+4+4+4+4+4+4+4+4 = _
  rw [pc];rfl

theorem words_loaded (s : State) {i : Nat} {d : Fin 32} (whereAt : (d,i) ∈ dest.zipIdx) :
    (loaded s).x d = load32 s.mem (regs s 20 + UInt32.ofNat (4*i)) := by
  have list : dest.zipIdx = [(14,0),(13,1),(12,2),(31,3),(30,4),(29,5),(28,6),(17,7),(16,8),(10,9)] := by decide +kernel
  rw [list] at whereAt
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at whereAt
  rcases whereAt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

end GlideRV.Bridge.Glue.Flow.Guard
