import rv32.glide.WorkerScoreTail
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerScore
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

variable {p : Platform} {code : Code} {m : M}

def emptyTail (m : M) :=
  let a := readStack m 18 144
  let b := readStack a 20 136
  let c := readStack b 21 132
  let d := readStack c 22 128
  let e := WorkerTime.jump d 0x40104bbc
  let f : M := ⟨{e.cpu with pc := e.cpu.pc+4},Clamp.put e.fp 15 0⟩
  let g := WorkerTime.set f 15 0x401e1000 4
  let h := WorkerTime.flw g 10 0xc7c34f80
  let i := WorkerTime.set h 8 0 2
  let j := WorkerTime.set i 15 0 2
  storeScore j

theorem empty_run (inst : Installed code) (pc : m.cpu.pc = 0x40104e06) (ok : Access p m) :
    Steps p code m (emptyTail m) 11 := by
  let a := readStack m 18 144
  let b := readStack a 20 136
  let c := readStack b 21 132
  let d := readStack c 22 128
  let e := WorkerTime.jump d 0x40104bbc
  let f : M := ⟨{e.cpu with pc := e.cpu.pc+4},Clamp.put e.fp 15 0⟩
  let g := WorkerTime.set f 15 0x401e1000 4
  let h := WorkerTime.flw g 10 0xc7c34f80
  let i := WorkerTime.set h 8 0 2
  let j := WorkerTime.set i 15 0 2
  have h1 : Steps p code m a 1 := by
    apply fetched (pc:=0x40104e06) (w:=0x494a) (op:=.ordinary (.ordinary (.assign 18 (.read 2 144 4))))
      inst pc (by decide +kernel) (by decide +kernel)
    exact effectRead p m _ _ _ (by decide +kernel) (ok.stack 144 (by decide))
  have h2 : Steps p code a b 1 := by
    apply fetched (pc:=0x40104e08) (w:=0x4a2a) (op:=.ordinary (.ordinary (.assign 20 (.read 2 136 4))))
      inst (by change m.cpu.pc+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    exact effectRead p a _ _ _ (by decide +kernel) (ok.stack 136 (by decide))
  have h3 : Steps p code b c 1 := by
    apply fetched (pc:=0x40104e0a) (w:=0x4a9a) (op:=.ordinary (.ordinary (.assign 21 (.read 2 132 4))))
      inst (by change m.cpu.pc+2+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    exact effectRead p b _ _ _ (by decide +kernel) (ok.stack 132 (by decide))
  have h4 : Steps p code c d 1 := by
    apply fetched (pc:=0x40104e0c) (w:=0x4b0a) (op:=.ordinary (.ordinary (.assign 22 (.read 2 128 4))))
      inst (by change m.cpu.pc+2+2+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    exact effectRead p c _ _ _ (by decide +kernel) (ok.stack 128 (by decide))
  have h5 : Steps p code d e 1 := by
    apply fetched (pc:=0x40104e0e) (w:=0xb37d) (op:=.ordinary (.ordinary (.jump 0x40104bbc)))
      inst (by change m.cpu.pc+2+2+2+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    rfl
  have h6 : Steps p code e f 1 := by
    apply fetched (pc:=0x40104bbc) (w:=0xf00007d3) (op:=.ordinary (.ordinary (.move 15 0)))
      inst rfl (by decide +kernel) (by decide +kernel)
    rfl
  have h7 : Steps p code f g 1 := by
    apply fetched (pc:=0x40104bc0) (w:=0x401e17b7) (op:=.ordinary (.ordinary (.assign 15 (.inc 0 0x401e1000))))
      inst rfl (by decide +kernel) (by decide +kernel)
    exact WorkerTime.loadConstant p f _ _ _ (by decide +kernel)
  have h8 : Steps p code g h 1 := by
    apply fetched (pc:=0x40104bc4) (w:=0xd047a507) (op:=.ordinary (.ordinary (.flw 10 15 0xfffffd04)))
      inst rfl (by decide +kernel) (by decide +kernel)
    exact WorkerTime.loadFloat p g _ _ _ _ _ absent.pc
      (by change (0x401e1000 : W)+0xfffffd04 = _;decide +kernel) (by decide +kernel) ok.bad ok.badBits
  have h9 : Steps p code h i 1 := by
    apply fetched (pc:=0x40104bc8) (w:=0x4401) (op:=.ordinary (.ordinary (.assign 8 (.inc 0 0))))
      inst rfl (by decide +kernel) (by decide +kernel)
    rfl
  have h10 : Steps p code i j 1 := by
    apply fetched (pc:=0x40104bca) (w:=0x4781) (op:=.ordinary (.ordinary (.assign 15 (.inc 0 0))))
      inst rfl (by decide +kernel) (by decide +kernel)
    rfl
  have h11 : Steps p code j (emptyTail m) 1 := by
    apply fetched (pc:=0x40104bcc) (w:=0xc4c0) (op:=.ordinary (.ordinary (.put 8 9 12 4)))
      inst rfl (by decide +kernel) (by decide +kernel)
    exact effectStore p j ok.result
  exact ((((((((((h1.join h2).join h3).join h4).join h5).join h6).join h7).join h8).join h9).join h10).join h11)

end GlideRV.Bridge.Glue.Flow.WorkerScore
