import rv32.Image
open Dwell LeanExe.RV32

-- Simulate the extracted words with the very same semantics used by exact_image.
-- The host comparator carries a separate history for WAMR.
def ram : Platform := ⟨fun _ => true, fun _ => false⟩

def executeFrame (m : Mem) (now raw fallback : UInt32) : IO State := do
  let args : State := {
    regs := fun j => match j.val + 1 with
      | 2 => 0x4ff80000
      | 11 => now
      | 12 => raw
      | 13 => fallback
      | _ => 0
    pc := functionPC, mem := m, trace := [], reads := 0 }
  let bytes := unpack appBytes
  let some entryState := setupFrom (bytes.take 13) ram args | throw (IO.userError "setup failed")
  let mut s := entryState
  for _ in [:54] do
    if [p53, p54, p55, p56].contains s.pc then return s
    let some t := step ram (fun _ => 0) (fetch (bytes.drop 13)) s
      | throw (IO.userError s!"RV32 stopped at {s.pc}")
    s := t
  throw (IO.userError "dispatch did not terminate")

abbrev FrameInput := UInt32 × UInt32 × UInt32

def trial (k : Nat) : List FrameInput :=
  (List.range 26).map fun i =>
    let id := if k = 0 then (if i < 5 then 0 else 1)
              else if k = 1 && i ≥ 8 && i < 16 then 1 else 0
    (UInt32.ofNat ((if k = 2 then 0xfffff000 else 1000) + i*1000), id, 0)

def cases : List (List FrameInput) :=
  [trial 0, trial 1, trial 2,
   [(0, 65534, 1), (4999, 65534, 1), (5000, 65534, 1), (5001, 65534, 2),
    (5002, 65535, 2), (5003, 31, 2), (5004, 32, 2), (5005, 30, 2),
    (5006, 65535, 0), (5010, 31, 0), (11000, 31, 1)],
   [(0, 0, 0), (4999, 0, 0), (4998, 0, 0), (4999, 0, 0)],
   [(0, 65535, 0), (50, 0, 0), (4050, 0, 0), (4051, 65535, 1), (5051, 0, 0),
    (10050, 0, 0), (10051, 0, 2), (10052, 1, 0), (15052, 1, 0), (15053, 0, 0)]]

def main : IO Unit := do
  for xs in cases, k in [:cases.length] do
    let mut mem : Mem := fun _ => 0
    for (now, raw, fallback) in xs, i in [:xs.length] do
      let t ← executeFrame mem now raw fallback
      mem := t.mem
      let target := [p53, p54, p55, p56].idxOf t.pc
      let bucket := load32 mem (cell B (key raw))
      IO.println s!"{k} {i} {now} {raw} {fallback} {target} {read mem 8} {read mem 12} {read mem 16} {read mem 20} {bucket}"
