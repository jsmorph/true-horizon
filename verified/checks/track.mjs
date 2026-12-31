import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("track");
const radial = calls("radial");
const approach = calls("approach");
const unit = x => 1e6+Math.round(x*1e6);
const position = x => 2e8+Math.round(x*1e6);
const project = (x,y,s,t) => call("trackLine",position(x),position(y),unit(s),unit(t));
let lines = 0, joins = 0, dropped = 0, endpoint = 0, south = 0, maxError = 0;
for (const row of frames("track")) {
  const [kind,...words] = row.split(" ");
  const [a,b,c,d,e,f] = words.map(Number);
  if (kind === "line") {
    const s = Math.sin(a*Math.PI/180), t = Math.cos(a*Math.PI/180);
    const [x,y] = project(b,c,s,t).map(z => (z-4e14)/1e12);
    const bound = (Math.abs(b)+Math.abs(c))/2e6+1e-12;
    assert.ok(Math.abs(x-(b*t-c*s))<=bound && Math.abs(y+b*s+c*t)<=bound,row);
    maxError = Math.max(maxError,Math.abs(x-d),Math.abs(y-e));
    ++lines;
  } else if (kind === "join") {
    const len = Math.hypot(a,b), s = a/len, t = b/len;
    const length = radial("planarRange",Math.abs(a)*1e6,Math.abs(b)*1e6);
    const angle = Math.round((360+Math.atan2(a,b)*180/Math.PI)*1000)%360000;
    const [x,y] = project(d-a,e-b,s,t);
    const [,origin] = project(d,e,s,t);
    const join = call("joinAhead",x,y,origin,length,angle,angle);
    assert.equal(join,+(c===1 || c===2),row);
    if (join!==f) {
      assert.deepEqual([c,d,e,join,f],[2,a,b,1,0],row);
      ++dropped;
    }
    if (c===2) ++endpoint;
    ++joins;
  } else {
    assert.equal(kind,"south");
    const [,remaining] = project(a,0,0,-1);
    const range = radial("planarRange",Math.abs(a)*1e6,0);
    assert.equal(remaining,4e14);
    assert.equal(approach("fixAction",0,range/1000,0,1,0),1);
    assert.equal(b,+(a<0));
    ++south;
  }
}
console.log("Track:",{lines,joins,endpoint,dropped,south,maxError});
assert.deepEqual([lines,joins,endpoint,dropped,south],[3528,1152,288,32,2]);
assert.ok(maxError<.0002);
