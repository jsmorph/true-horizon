import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("tiles");
let compared=0, immediate=0, delayed=0, exact=0, coarse=0, missing=0;
for (const line of frames("tiles")) {
  const [kind,...words] = line.split(" ");
  const args = words.map(Number);
  if (kind === "retry") {
    const [start,dt,stamp,count] = args;
    const now = (start+dt)>>>0;
    const retry = call("retryChunk",0,1,start,now);
    assert.equal(retry,+(dt>=2000));
    assert.equal(call("retryChunk",1,1,start,now),0);
    assert.equal(call("retryChunk",0,0,start,now),1);
    if (count!==1+retry) {
      assert.equal(stamp,start+1);
      assert.equal(start%2,0);
      if (!dt) { assert.equal(count,2); ++immediate; }
      else { assert.deepEqual([dt,count],[2000,1]); ++delayed; }
    }
    ++compared;
    continue;
  }
  assert.equal(kind,"sample");
  const [value,partial] = args.splice(-2);
  let [row,col] = args.splice(0,2), width=432000;
  if (col<0) col+=width;
  const levels=[];
  while (args.length) {
    const [k,i,j,state] = args.splice(0,4);
    const [a,b,index] = call("tileAddress",row,col,width);
    assert.deepEqual([k,i,j],[levels.length,a,b]);
    levels.push([state,32768+index%30000-15000]);
    if (k<7) [row,col] = call("parentCell",row,col,width);
    width/=2;
  }
  const [word,quality] = levels.reduceRight((z,y) =>
    call("tileSample",...y,...z),[32769,0]);
  assert.equal(word-32768,value,line);
  assert.equal(+(quality!==2),partial,line);
  if (quality===2) ++exact;
  else if (quality===1) ++coarse;
  else ++missing;
}
console.log("Tiles:",{compared,immediate,delayed,exact,coarse,missing});
assert.deepEqual([compared,immediate,delayed,exact+coarse+missing],[36,3,3,4096]);
assert.ok(missing>0 && coarse>0 && exact>0);
