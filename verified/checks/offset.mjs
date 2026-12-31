import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("offset");
const heading = calls("sensors");
const wrap = x => (x+360000)%360000;
const residual = (a,b) => wrap(b-a+180000)-180000;
const update = (cov,r,learn) => {
  const den = cov[0]+r;
  return call("roundCov",...call("updateCov",...cov,r,learn),den,den,den);
};
const check = ([p,c,u]) => {
  assert.ok(BigInt(p)*BigInt(u) >= BigInt(c)**2n);
  assert.ok(p>0);
};
let accepted = 0, rejected = 0, limit = 0, tracks = 0;
let cov, theta, rate, maxAngle = 0, maxRate = 0, maxVariance = 0;
for (const line of frames("offset")) {
  const [kind,...words] = line.split(" ");
  const args = words.map(Number);
  if (kind === "limit") {
    assert.equal(args[0],0);
    assert.equal(update([8100e6,0,22500],100,1)[0],100);
    ++limit;
  } else if (kind === "obs") {
    const [p,r,c,learn,angle,ok,t,v,P,C,U] = args;
    const [out,gate] = heading("correctHeading",0,wrap(angle*1000),p*1e6,r*1e6);
    assert.equal(gate,ok,line);
    const next = gate ? update([p*1e6,c,22500],r*1e6,learn) : [p*1e6,c,22500];
    check(next);
    const drift = gate ?
      call("driftRate",500,Math.abs(angle*1000),+(angle<0),c,(p+r)*1e6,learn) : 500;
    assert.ok(Math.abs(residual(out,t*1000)) < 1.05,line);
    assert.ok(Math.abs(drift-500-v*1000)<1.01,line);
    for (const [i,x] of [P,C,U].entries()) assert.ok(Math.abs(next[i]/1e6-x)<.00001,line);
    if (ok) ++accepted; else ++rejected;
  } else if (kind === "track") {
    const [ms,i,z,t,v,P,C,U] = args;
    if (!i) { cov = [16e6,0,22500]; theta = 359000; rate = 500; }
    const learn = +(i%3 !== 0);
    theta = wrap(theta+Math.round((rate-500)*ms/1000));
    cov = call("roundCov",...call("predictCov",...cov,1000,ms),1e6,1000,2000);
    check(cov);
    const nu = residual(theta,z*1000);
    const [out,gate] = heading("correctHeading",theta,z*1000,cov[0],4e6);
    assert.equal(gate,1);
    theta = out;
    rate = call("driftRate",rate,Math.abs(nu),+(nu<0),cov[1],cov[0]+4e6,learn);
    cov = update(cov,4e6,learn);
    check(cov);
    maxAngle = Math.max(maxAngle,Math.abs(residual(theta,t*1000))/1000);
    maxRate = Math.max(maxRate,Math.abs((rate-500)/1000-v));
    for (const [j,x] of [P,C,U].entries())
      maxVariance = Math.max(maxVariance,Math.abs(cov[j]/1e6-x));
    ++tracks;
  } else assert.fail(line);
}
console.log("Offset:", {accepted,rejected,limit,tracks,maxAngle,maxRate,maxVariance});
assert.deepEqual([accepted+rejected,limit,tracks],[648,1,360]);
assert.ok(maxAngle < .1 && maxRate < .03 && maxVariance < .005);
