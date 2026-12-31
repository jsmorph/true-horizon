import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("sensors");
const clock = calls("phase");

let reference, age, prev, gyro = 0, accel = 0, matched = 0;
const differences = {compass:0,taxi:0,gyro:0,repeat:0};
const rows = frames("sensors");
for (const line of rows) {
  const [kind,...rest] = line.split(" ");
  const [origin,b,c,d,e] = rest.map(Number);
  let panel, result;
  if (kind === "compass") {
    assert.equal(c,d,line);
    if (b === -1) {
      reference = age = 0;
      prev = (origin-200) >>> 0;
      assert.equal(c,0);
      continue;
    }
    // Keep the variance fixed to isolate the rejection policy. The
    // firmware propagates covariance and uses the actual sensor history.
    const now = (origin+200*b) >>> 0;
    const [corrected,ok] = call("correctHeading",reference,120000,320879,4000000);
    const step = call("referenceStep",reference,120000,corrected,ok,age,clock("tick32",prev,now),0);
    [reference,age] = step;
    assert.equal(step[2],Number(b === 41),line);
    result = reference/1000;
    panel = d;
    assert.equal(result,b > 40 ? 120 : 0,line);
    assert.equal(panel,origin === 0 || b > 40 ? 120 : 0,line);
    prev = now;
  } else if (kind === "taxi") {
    if (!d) age = prev = 0;
    const [next,action] = call("taxi",age,d-prev,1,1,b,0,c);
    const eligible = b >= 5 && c <= 15;
    assert.equal(action,eligible && d >= 3000 ? (b < 40 ? 2 : 1) : 0,line);
    age = next;
    prev = d;
    result = +(action > 0);
    panel = e;
    assert.equal(panel,+(eligible && (origin === 0 ? d === 0 || d > 3000 : d >= 3000)),line);
  } else if (kind === "gyro") {
    result = call("streamLost",4000+b,1,b,0,0);
    panel = c;
    assert.equal(result,+(b >= 1200),line);
    assert.equal(panel,+(origin === 0 || b >= 1200),line);
  } else {
    assert.equal(kind,"repeat");
    gyro = call("repeats",gyro,+(origin !== 0 && origin !== 110));
    accel = call("repeats",accel,+(origin !== 0 && origin !== 215));
    result = call("stuck",gyro,accel);
    panel = b;
    assert.equal(result,panel,line);
  }
  if (panel === result) matched++;
  else differences[kind]++;
}
assert.deepEqual(differences,{compass:41,taxi:6,gyro:3,repeat:0});
assert.equal(matched,583);
assert.deepEqual(call("referenceStep",0,120000,0,0,8001,1,1),[0,8002,0]);
assert.deepEqual(call("referenceStep",0,120000,0,0,8001,1,0),[120000,0,1]);
console.log(`Sensors: ${matched} matched, clock-zero differences ${JSON.stringify(differences)}`);
