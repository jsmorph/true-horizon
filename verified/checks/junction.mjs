import assert from "node:assert/strict";
import {calls,frames} from "./reference.mjs";
import {controller,sample} from "./procedure-ref.mjs";

const call=calls("junction");
let tangent=0, early=0, short=0, skipped=0;
for (const row of frames("junction")) {
  const [kind,...words]=row.split(" ");
  if (kind==="tangent") {
    const [dir,span,kt,m,chord,index]=words.map(Number);
    const angle=span*Math.PI/180;
    const run=controller([{type:"fix",to:[0,0],course:0},
      {type:"arc",to:[dir*2*(1-Math.cos(angle)),2*Math.sin(angle)],center:[2*dir,0],right:dir>0}]);
    run(sample(0,-5,kt),"start");
    const f=run(sample(0,-m/1000,kt));
    assert.deepEqual([f.step,f.desiredTrack,f.leadNm],[0,0,0],row);
    assert.ok(Math.abs(chord-(360+dir*span/2)%360)<.0001,row);
    early+=index;
    ++tangent;
  } else {
    assert.equal(kind,"short");
    const [kt,len,m,index]=words.map(Number);
    const run=controller([{type:"fix",to:[0,0],course:0},
      {type:"fix",to:[len/1000,0],course:90,lineFromPrevious:true},{type:"manual",course:180}]);
    run(sample(0,-5,kt),"start");
    const f=run(sample(0,-m/1000,kt));
    assert.ok(f.step<2,row);
    assert.equal(f.step,+(m/1000<=Math.min(kt/188.5,len/2000)),row);
    if (index===2) ++skipped;
    ++short;
  }
}
let bearings=0;
for (let a=0;a<360000;a+=1000) for (const b of [0,1,179999,180000,180001,359999,360000]) {
  const turn=call("turnGap",a,b);
  const d=Math.abs(a-b);
  assert.equal(turn,b===360000?360000:Math.min(d,360000-d));
  for (const right of [0,1]) {
    assert.equal(call("legBearing",4,1000,2000,b,right),
      b===360000?360000:(b+(right?90000:270000))%360000);
    ++bearings;
  }
}
for (const l of [0,1,2,3,501,300001,2000000,200000000]) {
  const x=call("leadWindow",90000,0,0,11000000,400000000,l);
  const y=call("leadWindow",90000,0,0,9000000,l,400000000);
  assert.ok(x+y<=l);
}
console.log("Junction:",{tangent,early,short,skipped,bearings});
assert.deepEqual([tangent,early,short,skipped,bearings],[336,202,140,56,5040]);
