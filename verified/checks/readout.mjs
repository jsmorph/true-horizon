import assert from "node:assert/strict";
import {calls,frames} from "./reference.mjs";
import {controller,sample} from "./procedure-ref.mjs";

const call=calls("readout");
let fly, holds=0, stale=0, courseMismatch=0, floors=0;
const names={19:"PT",20:"HA",21:"HF",22:"HM"};
for (const row of frames("readout")) {
  const [kind,...words]=row.split(" ");
  if (kind==="hold") {
    const [term,mode,right,kt,j,m,h,step,phase,holding,track,goal]=words.map(Number);
    if (!j) fly=controller([
      {type:"hold",to:[0,0],term:names[term],right:!!right,lengthNm:2,course:0,
        altitudeFt:1500,floorFt:1500},
      {type:"manual",course:45,floorFt:800}],{missedFirst:mode?0:null});
    const f=fly(sample(0,-m/1000,kt,h),j?"tick":"start");
    assert.deepEqual([f.step,f.phase,f.targetAltitudeFt],[step,phase,goal],row);
    assert.equal(f.holding,phase>0,row);
    assert.equal(f.desiredTrack,step===1?45:phase===1?180:0,row);
    if (holding!==+f.holding) { ++stale; assert.equal(j,0); }
    if (track!==f.desiredTrack) { ++courseMismatch; assert.ok([2,4,6,8].includes(j)); }
    ++holds;
  } else {
    assert.equal(kind,"floor");
    const [n,start,goal]=words.map(Number);
    const steps=Array.from({length:n},(_,i)=>({type:"manual",course:60,
      floorFt:i%4===1?null:500+(i*127)%1301}));
    const f=controller(steps,{missedFirst:0})(sample(0,0),"start",start);
    assert.equal(f.targetAltitudeFt,Number.isNaN(goal)?null:goal,row);
    ++floors;
  }
}
assert.deepEqual(call("modeFlags",2,1,3,1,3,0),[0,0,0]);
console.log("Readout:",{holds,stale,courseMismatch,floors});
assert.deepEqual([holds,stale,courseMismatch,floors],[288,32,60,2080]);
