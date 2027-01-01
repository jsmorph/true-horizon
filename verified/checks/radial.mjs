import {record} from "../runtime/record.mjs";
import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("radial");
import { readFileSync } from "node:fs";
const base = calls("horizon");
const path = process.argv[2] ?? "build";
const raw = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(path+"/radial.wasm"))).exports;
let roots = 0, points = 0, winds = 0, maxNm = 0, maxKnots = 0;
for (const r of [0n,1n,2n,65535n,65536n,123456789n,2n**31n,2n**32n-1n,2n**32n]) {
  for (const n of [r*r-1n,r*r,r*r+1n]) {
    if (n<0n || n>=2n**64n) continue;
    const q = raw.root32(n);
    record("radial")?.("root32", [n], q);
    assert.ok(q*q<=n && n<(q+1n)**2n);
    ++roots;
  }
}
for (const row of frames("radial")) {
  const [kind,...xs] = row.split(" ");
  if (kind === "point") {
    const [x,y,d] = xs.map(Number);
    const range = call("planarRange",Math.abs(x)*1000,Math.abs(y)*1000);
    maxNm = Math.max(maxNm,Math.abs(range/1e6-d));
    ++points;
  } else {
    assert.equal(kind,"wind");
    const [v,c,t,g,loss] = xs.map(x => x === "inf" ? Infinity : Number(x));
    const f = call("windForward",v*10,c*10);
    const [ok,rate] = base("windRate",v*10,c*10,f,Math.max(0,-t)*10,Math.max(0,t)*10,1000);
    assert.equal(ok,+Number.isFinite(loss),row);
    const ground = c<v ? Math.max(0,f/10+t) : 0;
    maxKnots = Math.max(maxKnots,Math.abs(ground-g));
    if (ok) assert.ok(rate+.001 >= loss,row);
    ++winds;
  }
}
console.log("Radial:",{roots,points,winds,maxNm,maxKnots});
assert.deepEqual([points,winds],[5329,1104]);
assert.ok(maxNm<.00001 && maxKnots<.1001);
