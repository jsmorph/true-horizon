// Generate boot checks from the pinned Wasm, independently of the C printer.
// Each export receives the same deterministic sequence of UInt64 arguments.
import {readFileSync, writeFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import assert from "node:assert/strict";

const ops = JSON.parse(readFileSync("build/core/operations.json", "utf8"));
const modules = new Map();
const rows = ops.map(([,file,name,n,r]) => {
  if (!modules.has(file)) {
    const bytes = readFileSync(`dist/${file}.wasm`);
    modules.set(file, new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports);
  }
  const input = Array.from({length:n}, (_,i) => 0x100000001n * BigInt(i+1));
  const fn = modules.get(file)[name];
  assert.equal(fn.length, n);
  const output = [fn(...input)].flat();
  assert.equal(output.length,r);
  if (process.argv[2] === "x86") {
    const actual = execFileSync(`build/x86/${file}`,[name,...input.map(String)],{encoding:"utf8"});
    assert.deepEqual(actual.trim().split(/\s+/).map(BigInt), output.map(x => BigInt.asUintN(64,x)),
                     file+"."+name);
  }
  return "  {" + output.map(x => BigInt.asUintN(64,x)+"ULL").join(",") + "},";
});
writeFileSync("build/core/Probes.inc", rows.join("\n")+"\n");
