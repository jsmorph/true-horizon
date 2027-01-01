import LeanExe.Encoding.Decode
import LeanExe.Native.CText

-- Each pair names a checked Wasm file and its disposable translation.
def main : List String → IO Unit
  | [] => pure ()
  | [_] => throw (IO.userError "Expected pairs of input.wasm output.inc")
  | input :: output :: rest => do
    let .ok m := Wasm.Encoding.decode (← IO.FS.readBinFile input)
      | throw (IO.userError s!"Invalid module {input}")
    let some t := LeanExe.Native.translate 1 m
      | throw (IO.userError s!"Translation failed for {input}")
    match t.text with
    | .ok source => IO.FS.writeFile output source
    | .error e => throw (IO.userError e)
    main rest
