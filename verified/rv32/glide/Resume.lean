import rv32.glide.GuardResult
open P4
namespace GlideRV.Bridge.Glue.Flow.Resume
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def words := (Geo.splitWords alternateRead.pc alternateRead.app).getD []
def image : Code := fun pc => words.lookup pc
def Installed (code : Code) := ∀ pc w, image pc = some w → code pc = some w

def schedule : List (W × Listed.Instr') := [
  (0x4010412c,.regular (.full (.lw 15 27 1248))),
  (0x40104130,.regular (.full (.sw 14 27 28 4))),
  (0x40104134,.regular (.full (.sw 13 27 28 8))),
  (0x40104138,.unsigned 14 27 1246),
  (0x4010413c,.unsigned 13 27 1244),
  (0x40104140,.regular (.full (.sw 12 27 28 12))),
  (0x40104144,.unsigned 12 27 896)]

theorem linked : alternateRead.ok 28 = true ∧ words.map Prod.fst = schedule.map Prod.fst ∧
    schedule.all (fun op => decide ((image op.1).bind Listed.parse = some op.2)) = true := by
  decide +kernel

structure Access (p : Platform) (a : W) : Prop where
  clock : Stream.Readable p (a+1248)
  field : ∀ k : W, k = 900 ∨ k = 904 ∨ k = 908 → Stream.Readable p (a+k)
  halfwords : ∀ k : W, k = 1246 ∨ k = 1244 ∨ k = 896 → Listed.readHalf p (a+k)

variable {pc : W} {i : Listed.Instr'}

theorem tick (inst : Installed code) (pos : s.pc = pc)
    (op : (pc,i) ∈ schedule) (out : Listed.effect p σ s i = some t) :
    Listed.run p σ code 1 s = some t := by
  have yes := List.all_eq_true.mp linked.2.2 _ op
  have dec : (image pc).bind Listed.parse = some i := of_decide_eq_true yes
  have good : (code s.pc).bind Listed.parse = some i := by
    rw [pos]
    cases h : image pc with
    | none => rw [h] at dec;contradiction
    | some w => rw [inst pc w h];rw [h] at dec;exact dec
  simp only [Listed.run,Listed.tick,good,Option.bind_some,out]

def stored (s : State) (k : W) (d : Fin 32) :=
  {s with pc := s.pc+4,mem := store32 s.mem (s.x 27+k) (s.x d)}

theorem sw {d : Fin 32} {lo : Fin 32} {k : W}
    (inst : Installed code) (pos : s.pc = pc)
    (op : (pc,Listed.Instr'.regular (.full (.sw d 27 28 lo))) ∈ schedule)
    (addr : sext 12 ((28:Fin 128).val*32+lo.val) = k)
    (write : Stream.Readable p (s.x 27+k)) :
    Listed.run p σ code 1 s = some (stored s k d) := by
  apply tick inst pos op
  rw [Listed.effect,Geo.executeI,exec,addr,storeWord,ite_eq_right (fun ne => ne write.1),
    ite_eq_right (show ¬p.device _ = true from by rw [write.2.1];decide),ite_eq_left write.2.2]
  rfl

def halfLoad (s : State) (k : W) (d : Fin 32) :=
  next s d (half s.mem (s.x 27+k))

theorem lhu {d : Fin 32} {k : W} (inst : Installed code) (pos : s.pc = pc)
    (op : (pc,Listed.Instr'.unsigned d 27 k) ∈ schedule)
    (read : Listed.readHalf p (s.x 27+k)) :
    Listed.run p σ code 1 s = some (halfLoad s k d) := by
  apply tick inst pos op
  rw [Listed.effect,ite_eq_left read];rfl

-- Equality of the entire post-state with the existing reload contract,
-- including the writes that precede the three halfword reads.
theorem executed (σ : Nat → W) (inst : Installed code) (pc : s.pc = readPC false)
    (maps : Access p (regs s 27)) :
    Listed.run p σ code 7 s = reload false s := by
  let a := next s 15 (load32 s.mem (regs s 27+1248))
  let b := stored a 900 14
  let c := stored b 904 13
  let d := halfLoad c 1246 14
  let e := halfLoad d 1244 13
  let g := stored e 908 12
  let h := halfLoad g 896 12
  have one : Listed.run p σ code 1 s = some a := by
    apply tick (i:=.regular (.full (.lw 15 27 1248))) inst pc (by decide +kernel)
    have read : Stream.Readable p (s.x 27+sext 12 (1248 : Fin 4096).val) := maps.clock
    rw [Listed.effect,Geo.executeI,exec,loadWord,ite_eq_right (fun ne => ne read.1),
      ite_eq_right (show ¬p.device _ = true from by rw [read.2.1];decide),ite_eq_left read.2.2]
    rfl
  have two : Listed.run p σ code 1 a = some b :=
    sw (d:=14) (lo:=4) (pc:=0x40104130) (k:=900) inst
      (by change s.pc+4 = _;rw [pc];rfl) (by decide +kernel) rfl (maps.field 900 (by decide))
  have three : Listed.run p σ code 1 b = some c :=
    sw (d:=13) (lo:=8) (pc:=0x40104134) (k:=904) inst
      (by change s.pc+4+4 = _;rw [pc];rfl) (by decide +kernel) rfl (maps.field 904 (by decide))
  have four : Listed.run p σ code 1 c = some d :=
    lhu (d:=14) (pc:=0x40104138) (k:=1246) inst
      (by change s.pc+4+4+4 = _;rw [pc];rfl) (by decide +kernel) (maps.halfwords 1246 (by decide))
  have five : Listed.run p σ code 1 d = some e :=
    lhu (d:=13) (pc:=0x4010413c) (k:=1244) inst
      (by change s.pc+4+4+4+4 = _;rw [pc];rfl) (by decide +kernel) (maps.halfwords 1244 (by decide))
  have six : Listed.run p σ code 1 e = some g :=
    sw (d:=12) (lo:=12) (pc:=0x40104140) (k:=908) inst
      (by change s.pc+4+4+4+4+4 = _;rw [pc];rfl) (by decide +kernel) rfl (maps.field 908 (by decide))
  have seven : Listed.run p σ code 1 g = some h :=
    lhu (d:=12) (pc:=0x40104144) (k:=896) inst
      (by change s.pc+4+4+4+4+4+4 = _;rw [pc];rfl) (by decide +kernel) (maps.halfwords 896 (by decide))
  have trace : Listed.run p σ code 7 s = some h :=
    Listed.append (Listed.append (Listed.append (Listed.append (Listed.append
      (Listed.append one two) three) four) five) six) seven
  obtain ⟨start,_,ops⟩ := read_code false
  obtain ⟨l,yes,shape⟩ := Option.map_eq_some_iff.mp ops
  have pos : h.pc = (window false).pc + UInt32.ofNat (window false).app.length := by
    change s.pc+4+4+4+4+4+4+4 = _
    rw [pc];decide +kernel
  rw [trace,show h = {h with pc := (window false).pc+UInt32.ofNat (window false).app.length}
    from by rw [←pos]]
  simp only [reload,pc,←start,beq_self_eq_true,guard,↓reduceIte,yes,shape,
    Option.bind_eq_bind,Option.bind,Option.pure_def]
  rfl

end GlideRV.Bridge.Glue.Flow.Resume
