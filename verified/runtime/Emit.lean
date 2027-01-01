import LeanExe.Encoding.Decode
import LeanExe.Native.CText

-- The caller compares these input bytes with the kernel-checked file first.
def main (args : List String) : IO Unit := do
  let [input, output] := args | throw (IO.userError "Expected input.wasm output.c")
  let .ok m := Wasm.Encoding.decode (← IO.FS.readBinFile input)
    | throw (IO.userError "Invalid chooser")
  let some t := LeanExe.Native.translate 1 m
    | throw (IO.userError "Chooser translation failed")
  match t.text with
  | .ok source => IO.FS.writeFile output source
  | .error e => throw (IO.userError e)
