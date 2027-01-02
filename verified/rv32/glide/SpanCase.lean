import rv32.glide.SpanRun
open P4
namespace GlideRV.Bridge.Glue.Flow.Span
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

-- Counterexample under an inconsistent returned packet. There are
-- exactly 12 slots, but packet word 32 contains index plus one = 13.
-- The bounded comparison increments misses and the later display path
-- still reads the would-be 13th field from the destination metadata.
def bad : M := ⟨{
    pc := start, trace := [], reads := 0
    regs := fun i => if i.val = 17 then 0x1000 else if i.val = 26 then 0x3000
      else if i.val = 1 then 0x4000 else 0
    mem := fun a => if a = 0x3000+1076 then 13 else if a = 0x1000+412 then 12
      else if a = 0x1000+896 then 1 else if a = 0x1000+932 then 42
      else if a = counterBase+36 then 10 else 0 },
    ⟨fun _ => 0,false⟩⟩

def ram : Platform := ⟨fun a => (a-0x1000).toNat < 960 || (a-0x3000).toNat < 1536 ||
    (a-0x4000).toNat < 384 || (a-counterBase).toNat < 44,fun _ => false⟩

def responses : Environment := ⟨fun _ _ => false,fun _ _ => 0,fun _ => false,fun _ dest m =>
  if dest == shadowCall then store32 (store32 m (0x4000+300) 1) (0x4000+304) 1 else m⟩

def clocks : Calls := ⟨fun m _ => if m.cpu.x 1 == 0x401041a4 then 12 else 19, fun m => m.fp⟩

def outcome (v : M) :=
  let m := v.cpu.mem
  (v.cpu.pc,load32 m (counterBase+12),load32 m (counterBase+28),m (0x3000+1252),
   load32 m (0x3000+1256),load32 m (0x3000+1292))

set_option maxRecDepth 54000 in
set_option maxHeartbeats 24000000 in
theorem inconsistent :
    (run ram image responses clocks 81 bad).map outcome =
      some (stop,1,12,1,1,42) := by decide +kernel

end GlideRV.Bridge.Glue.Flow.Span
