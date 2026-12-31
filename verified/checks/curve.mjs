import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("curve");
const deg = d => (d+1080)%360;
let total = 0, falseLap = 0, premature = 0, maxError = 0, cases = 0;
for (const row of frames("curve")) {
  const [dir,end,span,p,r,delta,track,cross,left,to,height] = row.split(" ").map(Number);
  const a = deg(end-dir*span), at = deg(a+dir*p);
  const [t,x,z] = call("arcFrame",a*1000,end*1000,at*1000,+(dir>0),r*1e6,r*1e6+delta*1e5);
  assert.deepEqual([t,x,z],[deg(at+dir*90)*1000,2e8-dir*delta*1e5,360000+(span-p)*1000]);
  const d = call("arcDistance",r*1e6,z);
  const exact = r*Math.max(0,span-p)*Math.PI/180;
  maxError = Math.max(maxError,Math.abs(d-exact*1e6));
  assert.ok(Math.abs(deg(t/1000-track+180)-180)<.0002,row);
  assert.ok(Math.abs((x-2e8)/1e6-cross)<.00001,row);
  if (left < -1e-4 && p < span) {
    assert.ok(span-p>=300,row);
    ++premature;
  } else assert.ok(Math.abs(left-r*(span-p)*Math.PI/180)<.0001,row);
  if (to>1 && p>=span) {
    assert.ok(p-span>=10 && d===0,row);
    ++falseLap;
  } else assert.ok(Math.abs(to-d/1e6)<.0001,row);
  if (end===0 && span===90 && p===100 && r===2 && !delta) {
    assert.ok(left<0 && to>12.2 && height>3940 && d===0,row);
    ++cases;
  }
  ++total;
}
console.log("Curve:",{total,falseLap,premature,cases,maxError});
assert.deepEqual([total,falseLap,premature,cases],[57510,1620,1530,2]);
assert.ok(maxError<.64);
