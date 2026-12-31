import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("glidepath");
function margin(angle,height,raise) {
  const tan = a => Math.tan(Math.PI*a/180);
  const below = Math.max(0,angle-(raise ? 1.3 : 1)*.35);
  const fraction = Math.round((1-tan(below)/tan(angle))*1e6);
  return call("dotMargin",height*1000,fraction,raise);
}
const hi = margin(3,600,1), lo = margin(3,600,0);
let age, cap, last, time;
let margins=0, framesSeen=0, delayed=0, maxFt=0;
for (const row of frames("glidepath")) {
  const [kind,...words] = row.split(" ");
  if (kind === "margin") {
    const [angle,h,raise,m] = words.map(Number);
    maxFt = Math.max(maxFt,Math.abs(margin(angle,h,raise)/1e9-m));
    ++margins;
    continue;
  }
  assert.equal(kind,"frame");
  const [origin,mode,ms,alt,vs,missed,nm,on,captured] = words.map(Number);
  const distance = Math.round(nm*1e6)+4e8;
  if (!ms) { age=cap=time=0; last=distance; }
  const jump = call("pathJump",last,distance);
  [age,cap] = call("pathWatch",age,cap,ms-time,1-missed,jump,
    alt*1000,Math.max(0,600-alt)*1000,hi,lo,+(vs<=-500));
  assert.equal(cap,captured,row);
  if (on !== +(age===2001)) {
    assert.deepEqual([origin,ms,on,age],[0,2000,0,2001],row);
    ++delayed;
  }
  ++framesSeen;
  time=ms;
  last=distance;
}
console.log("Glidepath:",{margins,framesSeen,delayed,maxFt});
assert.deepEqual([margins,framesSeen,delayed],[4010,420,2]);
assert.ok(maxFt<.002);
