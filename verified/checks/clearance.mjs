import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { openChooser } from "../chooser.mjs";
const {call} = openChooser(readFileSync("build/clearance.wasm"));
const ft = (m,v,t) => call("recoveryHeight",m,v,t)/14945334600;
let floors = 0, arrivals = 0, heights = 0, gains = 0;
let worstFloor = 0, worstGain = 0, worstHeight = 0;
const rows = execFileSync("build/clearance", {encoding:"utf8"}).trim().split("\n");
for (const line of rows) {
  const [tag,...rest] = line.split(" ");
  const [a,b,c,d,e,f,g,h,i] = rest.map(Number);
  if (tag === "floor") {
    const [valid,scaled] = call("floor42",a);
    assert.equal(valid,Number(b >= 0),line);
    if (valid) worstFloor = Math.max(worstFloor, Math.abs(scaled/42-b));
    assert(Math.abs(call("ceiling5",a)/5-c) < 0.0005,line);
    floors++;
  } else if (tag === "arrival") {
    assert.equal(call("arriving",1,a,b,0,c,0),d,line);
    assert.equal(call("arriving",1,a,b,1800,c,1),d,line);
    assert.equal(call("arriving",1,a,b,c ? 1000 : 900,c,0),0,line);
    assert.equal(call("arriving",0,a,b,0,c,1),0,line);
    arrivals++;
  } else if (tag === "height") {
    const [caution,warning,held] = call("buffers",a,b,1);
    assert(Math.abs(caution/10000-d)<0.00001 && Math.abs(warning/10000-e)<0.00001 &&
      Math.abs(held/10000-f)<0.00001,line);
    worstHeight = Math.max(worstHeight,Math.abs(ft(caution,c,6)-g),
      Math.abs(ft(warning,c,a ? 2 : 4)-h),Math.abs(ft(0,c,2)-i));
    heights++;
  } else {
    assert.equal(tag,"gain");
    const target = Math.max(a,b*Math.tan(Math.PI/30));
    const delta = Math.round(100*(target-a));
    const gain = call("pullGain",delta,c,d)/31381280000;
    const pull = Math.min(Math.max(0,c-d),delta/100/(9.80665/4));
    const reference = pull*pull*9.80665/8 + delta/100*Math.max(0,c-d-pull);
    assert(Math.abs(gain-reference) < 1e-8,line);
    const error = Math.abs(a*c + gain - e);
    assert(error < 0.005*Math.max(0,c-d) + 0.002,line);
    worstGain = Math.max(worstGain,error);
    gains++;
  }
}
assert.deepEqual([floors,arrivals,heights,gains],[1522,9132,72,6075]);
assert(worstFloor < 0.0001 && worstHeight < 0.002);
console.log(`Terrain: ${arrivals} arrivals matched. Largest differences over ${floors} floors, ` +
  `${heights} heights, ${gains} climb-outs: ${worstFloor.toFixed(6)} ft, ` +
  `${worstHeight.toFixed(6)} ft, ${worstGain.toFixed(4)} m`);
