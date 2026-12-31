import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("range");
const spatial = calls("spatial");
const raw = [], edge = [];
let sites = [], ranks = 0, short = 0, unknown = 0, rays = 0, polar = 0;
const height = x => 100*(65536+x);
function rank(all,x) {
  return all.reduceRight((n,y) =>
    call("countNear",n,x.dist,x.id,y.dist,y.id,y.ok),0);
}
for (const line of frames("range")) {
  const [kind,...words] = line.split(" ");
  const args = words.map(Number);
  if (kind === "ray") {
    const [step,h,mode,loss,reach,spare,at] = args;
    assert.equal(loss,600);
    const point = (d,g,field,known) =>
      call("glidePoint",height(h),100*loss,d,height(g),100000,field,known);
    let best = point(5000,0,1,1)[0], where = 0;
    const samples = [];
    for (let d=step; d<16000; d+=step) {
      const g = d === 2000 ? [0,3500,0,1800][mode] : 0;
      const known = +(mode !== 2 || d !== 2000);
      const [margin,tag] = point(d,g,0,known);
      if (known && d<4750 && margin<best) { best = margin; where = d; }
      if (!known) assert.equal(tag,3);
      samples.push([tag,d]);
    }
    const y = samples.reduceRight((tail,[t,d]) => call("rayReach",t,d,tail),0);
    assert.ok(Math.abs((best-1e12)/200000-spare)<.005,line);
    assert.ok(Math.abs(where-at*1000)<.01,line);
    const panel = Math.round(reach*1000);
    if (mode === 2) {
      assert.equal(y,2000-step);
      assert.ok(panel>y);
      ++unknown;
    } else if (y !== panel) {
      assert.equal(y-panel,step,line);
      ++short;
    }
    if (mode === 0 && h === 4000) {
      assert.equal(spare,0);
      assert.equal(y,5000);
      assert.equal(panel,step === 50 ? 4950 : 5000);
    }
    ++rays;
  } else if (kind === "edge") {
    const [i,v,out] = args;
    raw[i] = v*1000;
    edge[i] = Math.floor(out*1000);
  } else if (kind === "site") {
    const [id,flags,len,dist] = args;
    sites.push({id,ok:call("landField",flags,len),dist:Math.round(dist*1e8)});
  } else if (kind === "nearest") {
    const byRank = [];
    for (const site of sites.filter(s => s.ok)) {
      const j = rank(sites,site);
      if (j<12) byRank[j] = site.id;
    }
    assert.deepEqual(byRank,args);
    sites = [];
    ++ranks;
  } else if (kind === "polar") {
    const [size,last,nm0,nm1] = args;
    assert.deepEqual([size,last],[12,0]);
    assert.ok(nm1 < nm0);
    const xyz = (lat,sign) => [sign*Math.cos(lat*Math.PI/180),0,Math.sin(lat*Math.PI/180)]
      .map(x => Math.round((1+x)*1e7));
    const origin = xyz(89.9,1);
    const fields = Array.from({length:13},(_,id) => ({id,ok:1,
      dist:spatial("chord2",...origin,...xyz(id ? 89.9 : 89.65,id === 1 ? -1 : 1))}));
    assert.equal(rank(fields,fields[1]),11);
    assert.equal(rank(fields,fields[0]),12);
    ++polar;
  } else assert.fail(line);
}
assert.equal(raw.length,96);
for (let i=0;i<96;++i)
  assert.equal(call("smoothRay",raw[(i+95)%96],raw[i],raw[(i+1)%96]),edge[i]);
assert.deepEqual([rays,unknown,ranks,polar,short],[80,20,32,1,7]);
console.log("Range:", {rays,short,unknown,ranks,polar,smoothed:raw.length});
