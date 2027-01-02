import rv32.glide.WorkerScoreResult
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerScore
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

variable {p : Platform} {code : Code} {m : M}

structure RomEntry (m a : M) : Prop where
  pc : a.cpu.pc = rom
  ra : a.cpu.x 1 = returnPC
  sp : a.cpu.x 2 = m.cpu.x 2
  ptr : a.cpu.x 9 = m.cpu.x 9
  codeWord : a.cpu.x 8 = score m
  pathWord : a.cpu.x 18 = along m
  base : a.cpu.x 20 = m.cpu.x 20
  input : ScoreABI.signedPair (a.cpu.x 10) (a.cpu.x 11) = ((score m).toNat : Int)-2000000000
  mem : a.cpu.mem = m.cpu.mem

theorem enter_rom (inst : Installed code) (pc : m.cpu.pc = entry)
    (scoreMap : Span.normal p (m.cpu.x 2+104) 4 = true)
    (alongMap : Span.normal p (m.cpu.x 2+108) 4 = true) (nonzero : score m ≠ 0) :
    ∃ a, Steps p code m a 10 ∧ RomEntry m a := by
  let q := fetchedScore m
  have first : Steps p code m q 1 := begin inst pc scoreMap
  have loc : q.cpu.pc = 0x40104dc4 := by change m.cpu.pc+2 = _;rw [pc];rfl
  have nz : q.cpu.x 8 ≠ 0 := nonzero
  have jump := test (p:=p) inst loc
  rw [ite_eq_right nz] at jump
  let u := WorkerTime.jump q 0x40104dc6
  have second : Steps p code q u 1 := jump
  have body : Steps p code u (argStates u) 8 := args inst rfl alongMap
  have req := arguments u rfl
  exact ⟨argStates u,(first.join second).join body,
    ⟨req.pc,req.link,req.stack,req.owner,req.word,req.range,req.base,req.signedArg,req.mem⟩⟩

theorem score_zero (inst : Installed code) (pc : m.cpu.pc = entry)
    (scoreMap : Span.normal p (m.cpu.x 2+104) 4 = true) (zero : score m = 0)
    (ok : Access p m) :
    ∃ t, Steps p code m t 13 ∧ Result m t 0 0xc7c34f80 0 0 := by
  let q := fetchedScore m
  have first : Steps p code m q 1 := begin inst pc scoreMap
  have loc : q.cpu.pc = 0x40104dc4 := by change m.cpu.pc+2 = _;rw [pc];rfl
  have z : q.cpu.x 8 = 0 := zero
  have jump := test (p:=p) inst loc
  rw [ite_eq_left z] at jump
  let u := WorkerTime.jump q 0x40104e06
  have second : Steps p code q u 1 := jump
  have access : Access p u :=
    ⟨ok.stack,ok.result,ok.base,ok.two,ok.one,ok.bad,ok.twoBits,ok.oneBits,ok.badBits⟩
  have body : Steps p code u (emptyTail u) 11 := empty_run inst rfl access
  have result := empty_result u
  exact ⟨emptyTail u,(first.join second).join body,
    ⟨result.pc,result.stack,result.owner,result.feet,result.distance,result.ground,result.codeWord,
      result.memory,result.s2,result.s4,result.s5,result.s6⟩⟩

-- This statement separates linked instructions on either side of the
-- ROM call from the unresolved implementation of __floatdisf.
theorem score_nonzero (inst : Installed code) (pc : m.cpu.pc = entry)
    (scoreMap : Span.normal p (m.cpu.x 2+104) 4 = true)
    (alongMap : Span.normal p (m.cpu.x 2+108) 4 = true) (nonzero : score m ≠ 0)
    (library : ∀ a, RomEntry m a → ∃ b, Converted a b ∧ Access p b) :
    ∃ a b t, Steps p code m a 10 ∧ RomEntry m a ∧ Converted a b ∧ Steps p code b t 13 ∧
      Result b t (score m) (feetOf (score m)) (alongValue (along m)) (groundValue (along m)) ∧
      t.cpu.x 9 = m.cpu.x 9 ∧ t.cpu.x 2 = m.cpu.x 2 := by
  obtain ⟨a,preRun,req⟩ := enter_rom inst pc scoreMap alongMap nonzero
  obtain ⟨b,converted,access⟩ := library a req
  have ran := mature_run inst converted.pc access
  have result := mature_result b
  have codeWord : b.cpu.x 8 = score m := converted.score.trans req.codeWord
  have alongWord : b.cpu.x 18 = along m := converted.along.trans req.pathWord
  have value : b.fp.reg 10 = FP32.fromInt (((score m).toNat : Int)-2000000000) := by
    rw [converted.conversion,req.input]
  rw [codeWord,alongWord,value] at result
  unfold feetOf
  rw [ite_eq_right nonzero]
  exact ⟨a,b,mature b,preRun,req,converted,ran,result,
    result.owner.trans (converted.owner.trans req.ptr),
    result.stack.trans (converted.stack.trans req.sp)⟩

end GlideRV.Bridge.Glue.Flow.WorkerScore
