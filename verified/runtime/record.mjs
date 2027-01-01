// Capture only the synthetic checks. Each record carries the complete call
// and Node's result, including words too large to round-trip through Number.
import {appendFileSync, readFileSync} from "node:fs";
import assert from "node:assert/strict";

const path = "build/core/calls.bin";
const buffer = Buffer.allocUnsafe(64 * 1024);
const modules = new Map();
let used = 0;
function flush() {
  if (used) appendFileSync(path, buffer.subarray(0, used));
  used = 0;
}

export function record(module) {
  if (process.env.HORIZON_CAPTURE !== "1") return undefined;
  if (!modules.size) {
    process.on("exit", flush);
    const ops = JSON.parse(readFileSync("build/core/operations.json", "utf8"));
    ops.forEach(([, file, name, n, r], i) => {
      if (!modules.has(file)) modules.set(file, new Map());
      modules.get(file).set(name, {i,n,r});
    });
  }
  const names = modules.get(module);
  assert(names, module);
  return (name, input, result) => {
    const {i,n,r} = names.get(name);
    const output = Array.isArray(result) ? result : [result];
    assert.equal(n, input.length);
    assert.equal(r, output.length);
    if (used + 4 + (n+r)*8 > buffer.length) flush();
    used = buffer.writeUInt32LE(i, used);
    for (const word of input) used = buffer.writeBigUInt64LE(BigInt.asUintN(64,word), used);
    for (const word of output) used = buffer.writeBigUInt64LE(BigInt.asUintN(64,word), used);
  };
}
