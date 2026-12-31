import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("descent");
import { readFileSync } from "node:fs";
import { openFinal } from "../final.mjs";
const path = openFinal(Object.fromEntries(["track","curve","radial","descent"]
  .map(name => [name,readFileSync((process.argv[2] ?? "build")+"/"+name+".wasm")])));
const track = calls("track"), curve = calls("curve"), radial = calls("radial");
const ppm = d => Math.round(6076.12*Math.tan(d*Math.PI/180)*1e6);
const projection = (east,north) => track("trackLine",2e8+east,2e8+north,1e6,2e6)[1];
const chain = legs => legs.reduceRight((z,n) => call("appendLeg",n,z),0);
const arc = curve("arcFrame",270000,0,270000,1,2e6,2e6);
const turn = curve("arcDistance",2e6,arc[2]);
const last = radial("planarRange",0,2e6);
const near = (a,b,tolerance,row) => assert.ok(Math.abs(a-b) < tolerance,row);
let wide = 0, inflated = 0, bends = 0, lateral = 0, minima = 0;
for (const row of frames("descent")) {
  const [kind,...words] = row.split(" ");
  const [a,b,c,d,e,f,g,h] = words.map(Number);
  if (kind === "wide") {
    const along = projection(b*1e6,-c*1e6);
    const [distance,height] = call("pathProfile",0,along,ppm(3),90000,65586000);
    const nm = (distance-4e8)/1e6, ft = height/1000-65536;
    const guide = path.straight({aircraft:[b,-c],threshold:[0,0],from:[0,-7],
      course:a?0:null,groundKt:90,angle:3,crossingFt:50});
    assert.equal(guide.thresholdNm,nm);
    near(guide.pathAltitudeFt,ft,.000001,row);
    near(nm,d,.00001,row);
    near(ft,50+nm*6076.12*Math.tan(Math.PI/60),.001,row);
    if (!a && b) {
      near(e,Math.hypot(b,c),.00001,row);
      assert.ok(f>ft && e>nm);
      if (b===3 && c===4) near(f-ft,318.436,.002,row);
      ++inflated;
    } else {
      near(e,nm,.00001,row);
      near(f,ft,.005,row);
    }
    ++wide;
  } else if (kind === "bend") {
    const first = call("legLength",projection(3e6,-a*1e6));
    assert.equal(first,Math.max(0,a*1e6));
    const total = chain([first,turn,last]);
    const offset = projection(-b*1e6,-c*1000);
    const [distance,height,rate] = call("pathProfile",total,offset,ppm(d),e*1000,65586000);
    const nm = (distance-4e8)/1e6, ft = height/1000-65536;
    const full = path.route({aircraft:[3,-4-a],from:[0,-12],
      legs:[{to:[0,-4]},{to:[2,-2],center:[2,-4],right:true},{to:[2,0]}],
      threshold:[2+b,c/1000],finalCourse:0,angle:d,groundKt:e,crossingFt:50});
    assert.deepEqual([full.thresholdNm,full.pathAltitudeFt,full.pathFpm],[nm,ft,-rate/1000],row);
    near(nm,Math.max(0,a)+Math.PI+2+c/1000,.000001,row);
    near(ft,50+nm*6076.12*Math.tan(d*Math.PI/180),.001,row);
    near(rate/1000,Math.max(40,e)*ppm(d)/60e6,.000501,row);
    // Panel uses 101.269 ft per kt-minute and a rounded radian conversion.
    near(h,-rate/1000,.006,row);
    if (b) {
      near(f,Math.max(0,a)+Math.PI+2+(c<0?-1:1)*Math.hypot(b,c/1000),.00001,row);
      assert.ok(Math.abs(g-ft)>50,row);
      ++lateral;
    } else {
      near(f,nm,.00001,row);
      near(g,ft,.01,row);
    }
    ++bends;
  } else {
    assert.equal(kind,"limit");
    assert.equal(call("atMinimum",66036+b,66036,a),c,row);
    ++minima;
  }
}
assert.equal(chain([2e9,1]),2000000001);
assert.equal(chain([2e9,0]),2e9);
assert.deepEqual(call("pathProfile",2000000001,4e14,ppm(3),90000,65586000),[0,0,0]);
assert.deepEqual([wide,inflated,bends,lateral,minima],[56,24,480,240,16]);
console.log("Descent:",{wide,inflated,bends,lateral,minima});
const base = {center:[0,0],threshold:[0,2],groundKt:90,angle:3,crossingFt:50};
for (const dir of [-1,1]) {
  let prior = Infinity;
  for (let progress=0;progress<=105;++progress) {
    const a = (progress-90)*dir*Math.PI/180;
    const g = path.arc({...base,from:[-dir*2,0],right:dir===1,aircraft:[2*Math.sin(a),2*Math.cos(a)]});
    assert.equal(g.remainingDeg,90-progress);
    assert.ok(g.pathAltitudeFt<=prior);
    if (progress>=90) assert.deepEqual([g.thresholdNm,g.pathAltitudeFt],[0,50]);
    prior=g.pathAltitudeFt;
  }
}
assert.throws(() => path.arc({...base,right:true,from:[-2,0],aircraft:[0,0]}),RangeError);
assert.throws(() => path.arc({...base,right:true,from:[-1,0],aircraft:[0,2]}),RangeError);
assert.throws(() => path.straight({...base,course:0,aircraft:[0,202.01]}),RangeError);

let joins = 0;
for (const dir of [-1,1]) for (const r of [1,2,5]) for (const angle of [2,3,5]) {
  const from = [0,-7], a = [0,0], b = [dir*r,r], end = [dir*r,r+3];
  const legs = [{to:a},{to:b,center:[dir*r,0],right:dir>0},{to:end}];
  const setup = {angle,crossingFt:50,groundKt:90,threshold:end};
  for (const i of [0,1]) {
    const aircraft = legs[i].to;
    const before = path.route({...setup,aircraft,from:i?a:from,legs:legs.slice(i)});
    const after = path.route({...setup,aircraft,from:aircraft,legs:legs.slice(i+1)});
    for (const k of ["thresholdNm","pathAltitudeFt","pathFpm"]) assert.equal(before[k],after[k]);
    ++joins;
  }
}
console.log("Exact mixed route joins:",joins);
assert.equal(joins,36);
assert.throws(() => path.route({legs:[]}),RangeError);
assert.throws(() => path.route({...base,from:[0,0],aircraft:[0,0],
  legs:[{to:[1,0]}]}),RangeError);
assert.throws(() => path.route({...base,from:[0,0],aircraft:[0,0],
  legs:Array.from({length:11},(_,i)=>({to:[0,(i+1)*200]}))}),RangeError);

// Exercise quantization on both sides of north, changing speed and
// radial error. Half a degree past the longest arc is still on the exit side.
let samples = 0;
for (const dir of [-1,1]) for (const span of [5,90,175,315,358])
  for (const start of [0,1,89,179,270,359]) for (const r of [1,12,90]) {
    const point = (p,radius=r) => {
      const t = (start+dir*p)*Math.PI/180;
      return [radius*Math.sin(t),radius*Math.cos(t)];
    };
    const args = {center:[0,0],threshold:point(span),from:point(0),right:dir===1,
      angle:3.2,crossingFt:50};
    let old = Infinity;
    for (let p=0;p<=span+.5;p+=.25) {
      const g = path.arc({...args,groundKt:80+p%7,aircraft:point(p,r+.2*Math.sin(p))});
      assert.ok(g.pathAltitudeFt<=old);
      if (p>=span) assert.equal(g.pathAltitudeFt,50);
      old = g.pathAltitudeFt;
      ++samples;
    }
  }
console.log("Arc frames with varying speed and offset:",samples);
assert.equal(samples,136332);
