namespace Dwell

def unpack : List UInt8 → List UInt32
  | a :: b :: c :: d :: more =>
    UInt32.ofNat (a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat) :: unpack more
  | _ => []

end Dwell
