import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("sampling");
let cells = 0, boundaries = 0, maxHeight = 0, maxWet = 0;
for (const line of frames("sampling")) {
  const [kind,...args] = line.split(" ");
  if (kind === "spike") {
    const [lat,i,j,panel] = args.map(Number);
    const [row] = call("gridCell",90e6-lat,2500);
    const [col] = call("gridCell",180e6,2500);
    const a = [row,row,row+1,row+1].map((x,q) =>
      32768+(x === 59977 && col+q%2 === 216000 ? 1000 : 0));
    const [peak] = call("peakCell",...a);
    if (lat === 40020000) {
      assert.deepEqual([row,col,peak-32768],[59976,216000,1000]);
      assert.deepEqual([i,j,panel],[59975,216000,0]);
    } else assert.deepEqual([row,col,peak-32768],[i,j,panel]);
    ++boundaries;
    continue;
  }
  assert.equal(kind,"cell");
  const [k,lat,lon,i,j,a,b,c,d,h,w,top,wet] = args.map(Number);
  const s = 2500*2**k;
  const [row,r] = call("gridCell",90e6-lat,s);
  const [col,t] = call("gridCell",180e6+lon,s);
  assert.deepEqual([row,col],[i,j]);
  const v = [a,b,c,d].map(z => z+32768);
  const [height,water] = call("sampleCell",...v,r,t,s);
  assert.deepEqual(call("peakCell",...v),[top+32768,wet]);
  maxHeight = Math.max(maxHeight,Math.abs(height/(s*s)-32768-h));
  maxWet = Math.max(maxWet,Math.abs(water/(s*s)-w));
  ++cells;
}
assert.deepEqual([cells,boundaries],[512,3]);
assert.ok(maxHeight < 0.002 && maxWet < 2e-7);
console.log("Sampling:", {cells,boundaries,maxHeight,maxWet});
