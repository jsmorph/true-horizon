import assert from "node:assert/strict";
import {calls,frames} from "./reference.mjs";
import {controller,sample} from "./procedure-ref.mjs";

const call=calls("stepper");
let chains=0,split=0,framesSeen=0,mixed=0;
let run;
for (const row of frames("stepper")) {
  const [kind,...words]=row.split(" ");
  if (kind==="chain") {
    const [n,mode,visible,internal,course,target]=words.map(Number);
    const steps=Array.from({length:n},(_,i)=>({
      type:i===n-1?"manual":i%2?"intercept":"climb",course:10+i,
      altitudeFt:500+i,floorFt:500+i
    }));
    const fly=controller(steps,{missedFirst:mode?0:null});
    const f=fly(sample(0,0,90,2000),"start");
    assert.deepEqual(f.visited,steps.map((_,i)=>i),row);
    assert.deepEqual([f.step,+f.missed,f.desiredTrack,f.targetAltitudeFt],[n-1,mode,9+n,499+n],row);
    if (n<=4) assert.deepEqual([visible,internal,course,target],[n-1,n-1,9+n,499+n],row);
    else {
      assert.deepEqual([visible,internal,course],[3,4,13],row);
      ++split;
    }
    ++chains;
  } else if (kind==="map") {
    const [coded,manual,high,j,h,index,flag,past,end,state]=words.map(Number);
    if (!j) {
      const steps=[{type:"fix",to:[0,-5]},{type:"fix",to:[0,0],course:0,lineFromPrevious:true}];
      if (coded) steps.push({type:"climb",course:60,altitudeFt:800,floorFt:800},
        {type:"climb",course:90,altitudeFt:1200,floorFt:1200});
      run=controller(steps,{finalFix:0,missedPoint:1,missedFirst:coded?2:null,minimumFt:500});
    }
    const f=run(sample(0,j/10,90,h),!j?"start":j===1 && manual?"go":"tick",1);
    const go=j>=(high||manual&&coded ? 1 : 3);
    assert.deepEqual([f.step,+f.missed,+f.ended],[index,state,end],row);
    assert.deepEqual([f.missed,f.pastMissedPoint],[go,!go],row);
    if (f.missed!==!!flag || f.pastMissedPoint!==!!past) ++mixed;
    ++framesSeen;
  } else {
    assert.equal(kind,"boundary");
    assert.deepEqual(words.map(Number),[1,1]);
    const fly=controller([{type:"climb",course:0,altitudeFt:500},{type:"manual",course:180}],
      {missedFirst:1});
    const f=fly(sample(0,0),"start");
    assert.deepEqual([f.step,f.missed],[0,false]);
    assert.equal(fly(sample(0,0),"go").step,1);
    assert.equal(fly({},"stop").valid,false);
    assert.equal(fly(sample(0,0),"go").valid,false);
    assert.equal(fly(sample(0,0),"start").missed,false);
  }
}
assert.deepEqual(call("legMemory",1,2,1,66000),[0,0,0]);
assert.deepEqual(call("moveLeg",1,64,55,0,0,3,1),[55,1,0]);
assert.deepEqual(call("moveLeg",62,64,55,1,0,3,1),[62,1,0]);
assert.throws(()=>controller(Array.from({length:65},()=>({type:"manual",course:0}))),RangeError);
console.log("Stepper:",{chains,split,framesSeen,mixed});
assert.deepEqual([chains,split,framesSeen,mixed],[128,120,56,20]);
// Continuous local-plane approach, across both tangent joins and the MAP.
let pathSamples=0;
for (const dir of [-1,1]) {
  const fly=controller([
    {type:"fix",to:[0,-5]},
    {type:"fix",to:[0,0],lineFromPrevious:true},
    {type:"arc",center:[dir*2,0],right:dir===1,to:[dir*2,2]},
    {type:"fix",to:[dir*6,2],lineFromPrevious:true},
    {type:"climb",course:0,altitudeFt:1500,floorFt:1500}
  ],{finalFix:0,missedPoint:3,missedFirst:4,minimumFt:500,decision:true,
    threshold:[dir*6,2],crossingFt:50,angle:3,finalCourse:dir>0?90:270});
  let prior=Infinity;
  function check(x,y,d,step) {
    const f=fly(sample(x,y,120,500),prior===Infinity?"start":"tick",1);
    assert.deepEqual([f.step,f.onFinal,f.missed,f.belowMinimums],[step,true,false,true]);
    assert.ok(Math.abs(f.thresholdNm-d)<.000003);
    assert.ok(f.pathAltitudeFt<=prior);
    assert.equal(f.pastMissedPoint,d===0);
    prior=f.pathAltitudeFt;
    ++pathSamples;
  }
  for (let j=50;j>0;--j) check(0,-j/10,4+Math.PI+j/10,1);
  for (let j=0;j<90;++j) {
    const a=j*Math.PI/180;
    check(2*dir*(1-Math.cos(a)),2*Math.sin(a),4+Math.PI-2*a,2);
  }
  for (let j=40;j>=0;--j) check(dir*(6-j/10),2,j/10,3);
  assert.equal(prior,50);
  const go=fly(sample(6*dir,2,120,601));
  assert.deepEqual([go.visited,go.step,go.onFinal,go.missed,go.targetAltitudeFt],[[3,4],4,false,true,1500]);
}
console.log("Sequenced vertical path observations:",pathSamples);
assert.equal(pathSamples,362);
