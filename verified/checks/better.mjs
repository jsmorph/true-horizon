import assert from "node:assert/strict";
import {calls, frames} from "./reference.mjs";

const call = calls("better"), clock = calls("phase");
const original = [[],[],[]], verified = [[],[],[]];
let pending, age, previous, reports;
for (const row of frames("better")) {
  const [trial,second,tick,id,notice] = row.split(" ").map(Number);
  if (second === 0) {
    pending = age = 0;
    previous = tick;
    reports = new Set();
  }
  const dt = clock("tick32", previous, tick);
  previous = tick;
  const out = call("betterDwell", pending, age, dt, id, +reports.has(id), 0);
  [pending,age] = out;
  if (out[2]) {
    assert.equal(out[2], 1);
    reports.add(id);
    verified[trial].push([second,id]);
  }
  if (notice) original[trial].push([second,id]);
}
assert.deepEqual(original, [[[5,2]], [[5,1],[13,2],[21,1]], [[5,1]]]);
assert.deepEqual(verified, [[[10,2]], [[5,1],[13,2]], [[5,1]]]);
const test = (...args) => call("betterDwell", ...args);
assert.deepEqual(test(1,4999,1,1,0,1), [0,0,2]);
assert.deepEqual(test(1,4999,1,1,1,0), [0,0,0]);
assert.deepEqual(test(1,4999,1,0,0,0), [0,0,0]);
assert.deepEqual(test(1,4999,1,2,0,0), [2,0,0]);
console.log("Better: early B at 5 s, repeated A at 21 s, wrapped clock control passed");
