import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("spatial");
const bias = 1e6;
function inside(points, x, y) {
  return points.reduceRight((parity, a, i) => {
    const b = points[(i+1)%points.length];
    return call("edgeParity", ...[...a,...b,x,y].map(v => v+bias), parity);
  }, 0);
}
function crossings(points) {
  return points.flatMap((a, i) => {
    const b = points[(i+1)%points.length];
    const [n,d] = call("rayCut", ...(a[1] < b[1] ? [...a,...b] : [...b,...a])
      .map(v => v+bias), bias);
    return d ? [n/d-bias] : [];
  }).sort((a,b) => a-b);
}
function xyz(lat,lon) {
  const a = lat*Math.PI/180, b = lon*Math.PI/180;
  return [Math.cos(a)*Math.cos(b), Math.cos(a)*Math.sin(b), Math.sin(a)]
    .map(t => Math.round((1+t)*1e7));
}
let points, cuts, n, maxErr = 0, legs = 0, omitted = 0, seams = 0, queries = 0;
const near = [];
for (const row of frames("spatial")) {
  const [kind,...words] = row.split(" ");
  const [a,b,c,d,r] = words.map(Number);
  switch (kind) {
  case "shape":
    n = a;
    points = Array.from({length:4*n}, (_,i) => words.slice(2+2*i,4+2*i).map(Number));
    cuts = crossings(points);
    assert.deepEqual(cuts, Array.from({length:2*n},(_,i) => (i+1)*10000));
    assert.equal(b, Math.min(4,n));
    break;
  case "query": {
    const exact = inside(points,a,0);
    assert.equal(exact,cuts.filter(x => x>a).length%2);
    assert.equal(exact,b);
    assert.equal(c,a>80000 ? 0 : exact);
    omitted += exact-c;
    ++queries;
    break;
  }
  case "triangle": {
    const t = [[-a,-a-1],[a+1,a+2],[-2*a,0]];
    assert.equal(inside(t,0,0),1);
    const [num,den] = call("rayCut",bias-a,bias-a-1,bias+a+1,bias+a+2,bias);
    assert.equal(num-bias*den,1);
    assert.equal(den,2*a+3);
    if (!b) near.push(a);
    break;
  }
  case "seam": {
    const lon = Math.round(a*1e6);
    const delta = call("lonDelta",180e6+lon,180e6-lon);
    assert.equal(Math.abs(delta-360e6),200000);
    assert.equal(call("lonApply",180e6+lon,delta)-180e6,-lon);
    assert.ok(Math.abs(b)>180 && Math.abs(Math.abs(b)-180.1)<1e-5);
    ++seams;
    break;
  }
  case "leg": {
    const u = xyz(a,b), v = xyz(c,d);
    const q = call("chord2",...u,...v);
    const angle = x => 2*Math.asin(Math.sqrt(x)/2e7);
    const arc = q <= 2e14 ? angle(q) : Math.PI-angle(call("chord2",...u,...v.map(x => 2e7-x)));
    maxErr = Math.max(maxErr,Math.abs(arc*6371008.8/1852-r));
    ++legs;
    break;
  }
  default: assert.fail(row);
  }
}
assert.deepEqual([queries, omitted, legs, seams],[120,21,2401,2]);
assert.ok(near.includes(2565));
assert.ok(maxErr < 0.001);
console.log("Spatial:", {queries, omitted, near, seams, legs, maxErr});
