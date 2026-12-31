import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("airdata");
const unit = x => 1e6+Math.round(x*1e6);
let epochs=0, initial=0, alternating=0, sources=0, zero=0, maxWind=0;
const states = [];
for (const b of [0,1,500000,1000000,2000000]) {
  for (const g of [20000,99999,100000,100001,200000,1000000]) {
    for (const a of [29999,30000,100000,200000,1000000]) {
      const loss = BigInt(g-a)**2n*1000000n + 2n*BigInt(g)*BigInt(a)*BigInt(b);
      assert.equal(call("seedWind",g,a,b),+(a>=30000 && loss<=10000000000000000n));
    }
  }
}
for (const line of frames("airdata")) {
  const [kind,...words] = line.split(" ");
  const args = words.map(Number);
  if (kind === "show") {
    const [start,source,angle,p] = args;
    const y = call("headingSource",1,2,0,p*1e6,0,0,0,0);
    assert.equal(y,3);
    assert.equal(angle,75);
    if (!start) { assert.equal(source,2); ++zero; }
    else assert.equal(source,y);
  } else if (kind === "sources") {
    const [c,g,ca,ga,source] = args;
    const z = call("headingSource",1,c<0?0:2,ca,Math.max(0,c)*1e6,
      g<0?0:2,ga,Math.max(0,g)*1e6,0);
    assert.equal(z,source,line);
    ++sources;
  } else {
    assert.equal(kind,"wind");
    const [kt,tas,track,j,active,n,e,air] = args;
    const a = call("seedSpeed",kt*1000,tas*1000,1000);
    const rad = track*Math.PI/180;
    const axis = t => call("windAxis",kt*1000,a,unit(t),unit(t));
    const north = axis(Math.cos(rad)), east = axis(Math.sin(rad));
    const usable = call("seedWind",kt*1000,a,0);
    const onGrid = call("windUsable",a,north,east);
    if (usable !== onGrid) assert.equal(Math.abs(kt*1000-a),100000,line);
    if (kt>=20 && a>=30000) assert.equal(usable,+(Math.abs(kt*1000-a)<=100000));
    if (j===1) {
      states.length=0;
      if (kt<20) assert.deepEqual([a,active],[0,0]);
      else {
        assert.equal(air*1000,a,line);
        maxWind = Math.max(maxWind,Math.abs(n-(north-2e6)/1000),Math.abs(e-(east-2e6)/1000));
        if (!usable && active) ++initial;
      }
    }
    states.push(active);
    if (j===3 && !usable && kt>=20) {
      assert.deepEqual(states,[1,0,1],line);
      ++alternating;
    }
    ++epochs;
  }
}
console.log("AirData:",{epochs,initial,alternating,sources,zero,maxWind});
assert.deepEqual([epochs,initial,alternating,sources,zero],[1008,70,70,576,1]);
assert.ok(maxWind<.001);
