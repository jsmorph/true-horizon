import Lean

/- Independent reader for the executable bytes in each VGC file theorem.
   The host proposes symbol addresses; the kernel checks the actual bytes. -/
namespace VGC
private def le (b : ByteArray) (atByte n : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [:n] do
    v := v + b[atByte+i]!.toNat * 256^i
  return v

def extract (base size : Nat) : IO (List UInt8) := do
  let some path ← IO.getEnv "VGC_ELF" | throw (IO.userError "VGC_ELF not set")
  let b ← IO.FS.readBinFile path
  unless b.size ≥ 52 && (b.extract 0 7).data == #[127,69,76,70,1,1,1] &&
      le b 16 2 == 2 && le b 18 2 == 243 && le b 42 2 == 32 do
    throw (IO.userError "Expected a little-endian RV32 executable")
  let ph := le b 28 4
  let count := le b 44 2
  unless count > 0 && ph+32*count ≤ b.size && size > 0 && base+size < 2^32 do
    throw (IO.userError "Invalid ELF table or byte range")
  let mut found := none
  for j in [:count] do
    let pos := ph+j*32
    let off := le b (pos+4) 4
    let addr := le b (pos+8) 4
    let len := le b (pos+16) 4
    if le b pos 4 == 1 && le b (pos+24) 4 % 2 == 1 &&
        addr < base+size && base < addr+len then
      unless found.isNone && addr ≤ base && base+size ≤ addr+len && off+len ≤ b.size do
        throw (IO.userError "Invalid executable segment")
      let i := off + (base-addr)
      found := some (b.extract i (i+size)).data.toList
  let some bytes := found | throw (IO.userError "Missing executable segment")
  return bytes

elab "vgcElf% " addr:num size:num : term => do
  return Lean.toExpr (← extract addr.getNat size.getNat)
end VGC
