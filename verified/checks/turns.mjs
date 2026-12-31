import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("turns");
const track = calls("track"), steps = calls("approach");
const unit = x => 1e6+Math.round(x*1e6);
let leads=0, holds=0, stale=0, maxLead=0, maxCross=0, maxRemaining=0;
for (const row of frames("turns")) {
  const [kind,...words] = row.split(" ");
  const [kt,right,angle,t,fixed,x,course,cross,rem,phase,holding] = words.map(Number);
  if (kind === "lead") {
    const a = Math.abs(right)*Math.PI/180;
    const y = call("turnLead",kt*1000,Math.round(Math.sin(a)*1e6),unit(Math.cos(a)));
    maxLead = Math.max(maxLead,Math.abs(y/1e6-angle));
    ++leads;
  } else if (kind === "start") {
    const [,frame,p,on,direction] = words.map(Number);
    const [state] = steps("holdStep",frame,0,1,0,0,1,67536,0);
    assert.equal(p,state);
    assert.equal(direction,180);
    assert.equal(on,frame);
    if (on !== +(state>0)) ++stale;
  } else {
    assert.equal(kind,"out");
    const a = angle*Math.PI/180;
    const [u,v] = track("trackLine",2e8+x*1e6,201e6,unit(Math.sin(a)),unit(Math.cos(a)));
    const [leg,width] = call("holdSize",kt*1000,fixed*3e6,t);
    const [heading,off,left] = call("holdOut",angle*1000,right,u,v,leg,width);
    assert.equal(heading,course*1000);
    maxCross = Math.max(maxCross,Math.abs((off-8e14)/1e12-cross));
    maxRemaining = Math.max(maxRemaining,Math.abs((left-8e14)/1e12-rem));
    const lead = call("turnLead",kt*1000,0,0);
    const [state] = steps("holdStep",0,0,1,+(2*(left-8e14)<=lead*1e6),0,1,67536,0);
    assert.equal(state,phase,row);
    assert.equal(holding,0);
    ++holds;
  }
}
console.log("Turns:",{leads,holds,stale,maxLead,maxCross,maxRemaining});
assert.deepEqual([leads,holds,stale],[3249,7776,9]);
assert.ok(maxLead<.00001 && maxCross<.00005 && maxRemaining<.00005);
