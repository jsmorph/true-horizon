import Lean

/- Extract the independently located memory-mapped region of the ESP32-P4
   application image. Address and length are proposals, not trusted bytes.
   Image digest and chip ID are also checked by horizon_image.py. -/
namespace VGC
private def le (b : ByteArray) (atByte n : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [:n] do
    v := v + b[atByte+i]!.toNat * 256^i
  return v

def extractApp (base size : Nat) : IO (List UInt8) := do
  let some path ← IO.getEnv "VGC_APP" | throw (IO.userError "VGC_APP not set")
  let b ← IO.FS.readBinFile path
  unless b.size ≥ 56 && b[0]! == 0xe9 && le b 12 2 == 18 &&
      b[23]! == 1 && size > 0 && base+size < 2^32 do
    throw (IO.userError "Expected ESP32-P4 app and valid range")
  let mut pos := 24
  let mut found := none
  for _ in [:b[1]!.toNat] do
    unless pos+8 ≤ b.size-32 do throw (IO.userError "Truncated segment header")
    let addr := le b pos 4
    let len := le b (pos+4) 4
    pos := pos+8
    unless pos+len ≤ b.size-32 && addr+len ≤ 2^32 do
      throw (IO.userError "Invalid segment range")
    if addr < base+size && base < addr+len then
      unless found.isNone && addr ≤ base && base+size ≤ addr+len do
        throw (IO.userError "Ambiguous or incomplete app region")
      let i := pos+(base-addr)
      found := some (b.extract i (i+size)).data.toList
    pos := pos+len
  let some bytes := found | throw (IO.userError "Missing app region")
  return bytes

elab "vgcApp% " addr:num size:num : term => do
  return Lean.toExpr (← extractApp addr.getNat size.getNat)
end VGC
