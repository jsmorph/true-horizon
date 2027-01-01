import assert from "node:assert/strict";
import {calls,frames} from "./reference.mjs";
import {controller,sample} from "./procedure-ref.mjs";

const call=calls("passage");
let arcs=0, over=0, automatic=0, intercepts=0, wider=0, abeam=0;
for (const row of frames("passage")) {
  const [kind,...words]=row.split(" ");
  if (kind==="arc") {
    const [role,span,offset,h,index,missed]=words.map(Number);
    const point=a=>[-2*Math.sin(a*Math.PI/180),2*Math.cos(a*Math.PI/180)];
    const run=controller([{type:"fix",to:point(span)},
      {type:"arc",to:[0,2],center:[0,0],right:true,flyOver:role===1},
      {type:"manual",course:180}],role===2 ?
      {finalFix:0,missedPoint:1,missedFirst:2,minimumFt:500}:{});
    const f=run(sample(...point(offset),120,h),"start",1);
    const past=offset<=0;
    if (role===2) {
      const go=past && h>600;
      assert.deepEqual([f.step,f.missed,f.pastMissedPoint],[go?2:1,go,past&&!go],row);
      if (missed && !go) ++automatic;
    } else if (role===1) {
      assert.equal(f.step,past?2:1,row);
      if (index===2 && !past) ++over;
    } else assert.equal(f.step,index,row);
    ++arcs;
  } else if (kind==="intercept") {
    const [kt,angle,m,index]=words.map(Number);
    const run=controller([{type:"intercept",course:angle},{type:"fix",course:0,to:[0,5]}]);
    const f=run(sample(-m/1000,0,kt),"start");
    const tol=Math.max(.2,kt/188.5*(1-Math.cos(angle*Math.PI/180)));
    assert.equal(f.step,+(angle<15 || m/1000<=tol),row);
    assert.ok(index>=f.step,row);
    if (index!==f.step) ++wider;
    ++intercepts;
  } else {
    assert.equal(kind,"abeam");
    const [x,y,index,heading]=words.map(Number);
    const run=controller([{type:"fix",course:0,to:[0,0]},{type:"manual",course:0}]);
    run(sample(0,-1),"start");
    const f=run(sample(x/1000,y/1000));
    assert.equal(f.step,index,row);
    if (x===2500 && y===0) assert.deepEqual([heading,f.desiredTrack],[0,270]);
    else assert.ok(Math.abs(f.desiredTrack-heading)<.001,row);
    ++abeam;
  }
}
for (const map of [0,1]) {
  assert.equal(call("linePass",4e14+1,1,0,map),0);
  assert.equal(call("linePass",4e14,1,0,map),map?3:1);
  assert.equal(call("arcPass",360001,0,0,map),0);
  assert.equal(call("arcPass",360000,0,0,map),map?3:1);
}
assert.equal(call("altitudePass",0,0,2000000),0);
assert.equal(call("altitudePass",0,0,2000001),1);
console.log("Passage:",{arcs,over,automatic,intercepts,wider,abeam});
assert.deepEqual([arcs,over,automatic,intercepts,wider,abeam],[96,8,14,264,11,9]);

// The first low matters only on or after crossing. The climb trigger is
// inclusive at 150 ft, while the minimums trigger is strict at 100 ft.
for (const dir of [-1,1]) {
  const fly=controller([
    {type:"fix",to:[-2*dir,0]},
    {type:"arc",to:[0,2],center:[0,0],right:dir===1},
    {type:"manual",course:180}
  ],{finalFix:0,missedPoint:1,missedFirst:2,minimumFt:500});
  const at=(height,cmd="tick")=>fly(sample(0,2,120,height),cmd,1);
  assert.equal(fly(sample(-2*dir,0,120,250),"start",1).missed,false);
  assert.equal(at(500).missed,false); // 250 ft was before the MAP
  assert.equal(at(600).missed,false);
  assert.equal(at(601).missed,true);
  assert.equal(at(450,"start").missed,false);
  assert.equal(at(null).missed,false);
  assert.equal(at(599).missed,false);
  assert.equal(at(600).missed,true);
  assert.equal(at(600,"start").missed,false); // reset the previous low
}
