import assert from "node:assert/strict";
import {calls,frames} from "./reference.mjs";
import {controller,sample} from "./procedure-ref.mjs";

const call=calls("vectors");
const original=[
  {type:"fix",to:[-5,-7]},{type:"fix",to:[0,0],course:0},
  {type:"fix",to:[0,5],lineFromPrevious:true},{type:"manual",course:180}
];
const setup=circuit=>controller(original,{finalFix:1,missedPoint:2,missedFirst:3,circuit});
let joined=0, divergent=0, duplicate=0;
const run=setup(false);
run(sample(-5,-7),"start");
for (const row of frames("vectors")) {
  const [kind,...words]=row.split(" ");
  if (kind==="join") {
    const [c,x,y,hdg,step,n,faf,map,first,east,north]=words.map(Number);
    const chosen=call("chooseJoin",2,3,1,+(y>0 && y<=5 && Math.abs(x)<=2.5 && (hdg<90||hdg>270)));
    const selected=call("joinKind",2,chosen,4,0,Math.round(Math.hypot(x,y)*1e6),
      Math.round(Math.atan2(Math.abs(x),-y)*180000/Math.PI),c,4e14+x*1e12);
    const fly=setup(!!c);
    fly(sample(-5,-7),"start");
    const f=fly(sample(x,y,90,1000,hdg),"vectors");
    assert.equal(f.count,4+!!selected,row);
    assert.equal(f.visited[0],chosen-1,row);
    assert.deepEqual([step,n,faf,map,first],[chosen-1,f.count,1+!!selected,2+!!selected,3+!!selected],row);
    if (selected) {
      const [u,v]=call("joinOffset",selected,1e6,2e6);
      assert.deepEqual([east,north],[(u-4e6)/1e6,(v-4e6)/1e6],row);
    }
    ++joined;
  } else if (kind==="again") {
    const [n,count,faf,step]=words.map(Number);
    const f=run(sample(1,0,90,1000,180),"vectors");
    assert.deepEqual([f.step,f.count],[1,5],row);
    assert.deepEqual([count,faf,step],[Math.min(64,4+n),Math.min(61,1+n),Math.min(61,n)],row);
    if (count>f.count) ++duplicate;
    if (step===faf) ++divergent;
  } else {
    assert.equal(kind,"return");
    assert.deepEqual(words.map(Number),[1,1]);
    assert.equal(run(sample(0,0),"go").missed,true);
    const f=run(sample(0,-4,90,1000,0),"vectors");
    assert.deepEqual([f.step,f.missed,f.count],[1,false,4],row);
  }
}
assert.equal(call("joinKind",2,2,64,0,0,0,0,4e14),0);
assert.equal(call("joinKind",2,2,63,0,500000,45000,0,4e14),0);
assert.equal(call("joinKind",2,2,63,0,500000,45001,0,4e14),1);
console.log("Vectors:",{joined,duplicate,divergent});
assert.deepEqual([joined,duplicate,divergent],[240,64,5]);
