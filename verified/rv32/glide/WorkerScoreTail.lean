import rv32.glide.WorkerScoreArgs
open P4
namespace GlideRV.Bridge.Glue.Flow.WorkerScore
set_option maxHeartbeats 8000000
set_option maxRecDepth 65000

variable {p : Platform} {code : Code} {m : M}

def readStack (m : M) (r : R) (k : W) :=
  WorkerTime.set m r (load32 m.cpu.mem (m.cpu.x 2+k)) 2

def storeScore (m : M) : M :=
  ⟨{m.cpu with pc := m.cpu.pc+2, mem := patch m.cpu.mem (m.cpu.x 9+12) (m.cpu.x 8) 4},m.fp⟩

theorem effectRead (p : Platform) (m : M) (w : W) (r : R) (k : W)
    (width : Span.width w = 2) (mapped : Span.normal p (m.cpu.x 2+k) 4 = true) :
    effect p m w (.ordinary (.ordinary (.assign r (.read 2 k 4)))) = some (readStack m r k) := by
  by_cases z : r.val = 0 <;>
    simp only [effect,WorkerTime.effect,Span.access,mapped,↓reduceIte,Span.execute,Span.integer,
      Span.target,Span.memory,Span.floating,Span.Expr.eval,readStack,WorkerTime.set,State.setX,z,width] <;> rfl


theorem effectStore (p : Platform) (m : M) (mapped : Span.normal p (m.cpu.x 9+12) 4 = true) :
    effect p m 0xc4c0 (.ordinary (.ordinary (.put 8 9 12 4))) = some (storeScore m) := by
  change (if Span.normal p (m.cpu.x 9+12) 4 then _ else none) = _
  rw [mapped]
  rfl

structure Access (p : Platform) (m : M) : Prop where
  stack : ∀ k : W, k ∈ [128,132,136,144] → Span.normal p (m.cpu.x 2+k) 4 = true
  result : Span.normal p (m.cpu.x 9+12) 4 = true
  base : m.cpu.x 20 = 0x401e1000
  two : Span.normal p twoThousand.pc 4 = true
  one : Span.normal p thousand.pc 4 = true
  bad : Span.normal p absent.pc 4 = true
  twoBits : load32 m.cpu.mem twoThousand.pc = 0x44fa0000
  oneBits : load32 m.cpu.mem thousand.pc = 0x447a0000
  badBits : load32 m.cpu.mem absent.pc = 0xc7c34f80

def mature (m : M) :=
  let a := WorkerTime.set m 15 0x401e1000 4
  let b := WorkerTime.flw a 13 0x44fa0000
  let c := WorkerTime.cvt b 15 18
  let d := WorkerTime.flw c 14 0x447a0000
  let e := WorkerTime.div d 10 10 13
  let f := WorkerTime.set e 15 (P4.flag (decide (e.cpu.x 0 < e.cpu.x 18))) 4
  let g := readStack f 20 136
  let h := readStack g 18 144
  let i := readStack h 21 132
  let j := readStack i 22 128
  let k := WorkerTime.div j 15 15 14
  let l := WorkerTime.jump k 0x40104bcc
  storeScore l

theorem mature_run (inst : Installed code) (pc : m.cpu.pc = returnPC) (ok : Access p m) :
    Steps p code m (mature m) 13 := by
  let a := WorkerTime.set m 15 0x401e1000 4
  let b := WorkerTime.flw a 13 0x44fa0000
  let c := WorkerTime.cvt b 15 18
  let d := WorkerTime.flw c 14 0x447a0000
  let e := WorkerTime.div d 10 10 13
  let f := WorkerTime.set e 15 (P4.flag (decide (e.cpu.x 0 < e.cpu.x 18))) 4
  let g := readStack f 20 136
  let h := readStack g 18 144
  let i := readStack h 21 132
  let j := readStack i 22 128
  let k := WorkerTime.div j 15 15 14
  let l := WorkerTime.jump k 0x40104bcc
  have h1 : Steps p code m a 1 := by
    apply fetched (pc:=returnPC) (w:=0x401e17b7) (op:=.ordinary (.ordinary (.assign 15 (.inc 0 0x401e1000))))
      inst pc (by decide +kernel) (by decide +kernel)
    exact WorkerTime.loadConstant p m _ _ _ (by decide +kernel)
  have h2 : Steps p code a b 1 := by
    apply fetched (pc:=0x40104de4) (w:=0xae8a2687) (op:=.ordinary (.ordinary (.flw 13 20 0xfffffae8)))
      inst (by change m.cpu.pc+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    exact WorkerTime.loadFloat p a _ _ _ _ _ twoThousand.pc
      (by change m.cpu.x 20+0xfffffae8 = _;rw [ok.base];decide +kernel)
      (by decide +kernel) ok.two ok.twoBits
  have h3 : Steps p code b c 1 := by
    apply fetched (pc:=0x40104de8) (w:=0xd01977d3) (op:=.ordinary (.cvt 15 18))
      inst (by change m.cpu.pc+4+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    rfl
  have h4 : Steps p code c d 1 := by
    apply fetched (pc:=0x40104dec) (w:=0xa107a707) (op:=.ordinary (.ordinary (.flw 14 15 0xfffffa10)))
      inst (by change m.cpu.pc+4+4+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    exact WorkerTime.loadFloat p c _ _ _ _ _ thousand.pc
      (by change (0x401e1000 : W)+0xfffffa10 = _;decide +kernel) (by decide +kernel) ok.one ok.oneBits
  have h5 : Steps p code d e 1 := by
    apply fetched (pc:=0x40104df0) (w:=0x18d57553) (op:=.ordinary (.divide 10 10 13))
      inst (by change m.cpu.pc+4+4+4+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    rfl
  have h6 : Steps p code e f 1 := by
    apply fetched (pc:=0x40104df4) (w:=0x012037b3) (op:=.ordinary (.ordinary (.assign 15 (.sltu 0 18))))
      inst (by change m.cpu.pc+4+4+4+4+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    rfl
  have h7 : Steps p code f g 1 := by
    apply fetched (pc:=0x40104df8) (w:=0x4a2a) (op:=.ordinary (.ordinary (.assign 20 (.read 2 136 4))))
      inst (by change m.cpu.pc+4+4+4+4+4+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    exact effectRead p f _ _ _ (by decide +kernel) (ok.stack 136 (by decide))
  have h8 : Steps p code g h 1 := by
    apply fetched (pc:=0x40104dfa) (w:=0x494a) (op:=.ordinary (.ordinary (.assign 18 (.read 2 144 4))))
      inst (by change m.cpu.pc+4+4+4+4+4+4+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    exact effectRead p g _ _ _ (by decide +kernel) (ok.stack 144 (by decide))
  have h9 : Steps p code h i 1 := by
    apply fetched (pc:=0x40104dfc) (w:=0x4a9a) (op:=.ordinary (.ordinary (.assign 21 (.read 2 132 4))))
      inst (by change m.cpu.pc+4+4+4+4+4+4+2+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    exact effectRead p h _ _ _ (by decide +kernel) (ok.stack 132 (by decide))
  have h10 : Steps p code i j 1 := by
    apply fetched (pc:=0x40104dfe) (w:=0x4b0a) (op:=.ordinary (.ordinary (.assign 22 (.read 2 128 4))))
      inst (by change m.cpu.pc+4+4+4+4+4+4+2+2+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    exact effectRead p i _ _ _ (by decide +kernel) (ok.stack 128 (by decide))
  have h11 : Steps p code j k 1 := by
    apply fetched (pc:=0x40104e00) (w:=0x18e7f7d3) (op:=.ordinary (.divide 15 15 14))
      inst (by change m.cpu.pc+4+4+4+4+4+4+2+2+2+2 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    rfl
  have h12 : Steps p code k l 1 := by
    apply fetched (pc:=0x40104e04) (w:=0xb3e1) (op:=.ordinary (.ordinary (.jump 0x40104bcc)))
      inst (by change m.cpu.pc+4+4+4+4+4+4+2+2+2+2+4 = _;rw [pc];rfl) (by decide +kernel) (by decide +kernel)
    rfl
  have h13 : Steps p code l (mature m) 1 := by
    apply fetched (pc:=0x40104bcc) (w:=0xc4c0) (op:=.ordinary (.ordinary (.put 8 9 12 4)))
      inst rfl (by decide +kernel) (by decide +kernel)
    exact effectStore p l ok.result
  exact ((((((((((((h1.join h2).join h3).join h4).join h5).join h6).join h7).join h8).join h9).join h10).join h11).join h12).join h13)

end GlideRV.Bridge.Glue.Flow.WorkerScore
