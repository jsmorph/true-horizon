module
public import Horizon.Chooser
public import LeanExe.Encoding.Correctness
public import LeanExe.Encoding.RoundTrip

@[expose] public section
namespace Horizon
open Wasm

/-- A file is the exact encoding of the claimed module. Its decoded program
    satisfies the contract, and a different byte sequence cannot certify as
    the same encoding. This also covers changes to non-executed bytes. -/
structure Certified (contract : Wasm.Module → Prop) (m : Wasm.Module)
    (file : ByteArray) : Prop where
  exactBytes : Encoding.encode m = .ok file
  roundTrip : Encoding.decode file = .ok m
  valid : Encoding.ValidBinary file
  represents : Encoding.Represents contract file
  decoded : ∀ m', Encoding.decode file = .ok m' → contract m'
  unique : ∀ other, Encoding.encode m = .ok other → other = file

theorem certify {contract : Wasm.Module → Prop} {m : Wasm.Module} {file : ByteArray}
    (valid : Encoding.Spec.Validity.Module m) (satisfies : contract m)
    (encode : Encoding.encode m = .ok file) (decode : Encoding.decode file = .ok m) :
    Certified contract m file := by
  refine ⟨encode, decode, Encoding.encode_valid _ _ valid encode,
    ⟨m, Encoding.encode_correct _ _ encode, satisfies⟩, ?_, ?_⟩
  · intro m' h
    have eq := Except.ok.inj (decode.symm.trans h)
    exact eq ▸ satisfies
  · intro other h
    exact Except.ok.inj (h.symm.trans encode)

theorem certify_chooser {m : Wasm.Module} {file : ByteArray}
    (interface : ChooserABI m)
    (encode : Encoding.encode m = .ok file) (decode : Encoding.decode file = .ok m) :
    Certified (fun d => ChooserABI d ∧ Selection d) m file :=
  certify interface.valid ⟨interface, interface.selection⟩ encode decode

end Horizon
