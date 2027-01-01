// Probe the word ABI beyond the engineering domains used by the panel tests.
// These cases check translation and transport, not physical interpretations.
import {readFileSync, readdirSync} from "node:fs";
import assert from "node:assert/strict";
import {record} from "./record.mjs";

const ops = JSON.parse(readFileSync("build/core/operations.json", "utf8"));
let seed = 37n;
function random() {
  seed = BigInt.asUintN(64, seed * 6364136223846793005n + 1n);
  return seed;
}
for (const file of readdirSync("dist").filter(f => f.endsWith(".wasm"))) {
  const module = file.slice(0, -5);
  const wasm = new WebAssembly.Instance(new WebAssembly.Module(readFileSync("dist/"+file))).exports;
  const api = ops.filter(([,name]) => name === module);
  const names = Object.keys(wasm).filter(name => typeof wasm[name] === "function"
                                        && name !== "alloc" && name !== "release");
  assert.deepEqual(names.sort(), api.map(([, ,name]) => name).sort());
  const save = record(module);
  for (const [, ,name,n] of api) {
    const fn = wasm[name];
    assert.equal(fn.length, n);
    for (const x of [0n, 1n, 2n**32n-1n, 2n**32n, 2n**63n, 2n**64n-1n]) {
      const input = Array(n).fill(x);
      save(name, input, fn(...input));
    }
    for (let j=0; j<128; ++j) {
      const input = Array.from({length:n}, random);
      save(name, input, fn(...input));
    }
  }
}
