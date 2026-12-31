import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("approach");
const alt = ft => 65536+ft;
let chain = 0, legs = 0, holds = 0, mixed = 0, stale = 0, past = 0, misses = 0;
let state, low, goals = 0;
for (const line of frames("approach")) {
  const [kind,...numbers] = line.split(" ");
  const [a,b,c,d,e,f] = numbers.map(Number);
  switch (kind) {
  case "goal": {
    const encode = x => x ? alt(x) : 0;
    const y = call("approachTarget",+(a===2),+(a===1),encode(b),encode(c),
      encode(Math.max(b,d)),0,alt(1800));
    assert.equal(y,encode(e),line);
    ++goals;
    break;
  }
  case "chain": {
    // Right fold over a complete chain, with positive identifiers.
    let tail = [0,0,0];
    for (let i=a; i>=0; --i) {
      const goal = call("approachTarget",0,0,alt(i === a ? 2500 : 1000+i),0,0,0,0);
      const done = call("courseDone",i===a ? 3 : 1,alt(2000),goal,0,+(i<a),0,0,0,0);
      tail = call("resolveLeg",done,i+1,i===a ? 270 : 3*i,goal,...tail);
    }
    assert.deepEqual(tail,[a+1,270,alt(2500)],line);
    if (a < 4) assert.deepEqual([b,c,d,e],[a,a,270,2500],line);
    else {
      assert.deepEqual([b,c,d,e],[4,3,9,a===4 ? 2500 : 1004],line);
      mixed++;
    }
    chain++;
    break;
  }
  case "miss": {
    if (!c) state = low = 0;
    const result = call("missedPoint",state,1,low,alt(b+c),alt(500));
    [state,,low] = result;
    assert.equal(d,state,line);
    if (e !== state) {
      assert(!a && !e && state && (c === 150 || b+c > 600),line);
      stale++;
    }
    if (result[1] !== f) {
      assert(!a && state && f && !result[1],line);
      past++;
    }
    misses++;
    break;
  }
  case "leg": {
    // For 20° intercept at 60 kt the computed lead is below 0.2 NM.
    const done = a === 0 ? +(call("fixAction",Math.max(0,c),Math.abs(c),0,b,0) === 1) :
      call("courseDone",a,alt(950+c),b ? alt(1000) : 0,a===4 ? (c>0 ? 1571 : 0) : Math.abs(c),
        1,1,b ? 100 : 200,Math.abs(c),0);
    assert.equal(done,d,line);
    legs++;
    break;
  }
  case "hold": {
    const [phase,lap,done] = call("holdStep",a,0,0,+(a===1),+(a!==1),b,alt(c),alt(1000));
    assert.deepEqual([done,done ? 0 : phase,done ? 0 : lap],[d,e,f],line);
    holds++;
    break;
  }
  default: assert.fail(line);
  }
}
assert.equal(goals,81);
assert.deepEqual([chain,mixed,legs,holds,misses,stale,past],[63,60,130,72,36,3,10]);
console.log(`Approach: ${goals} targets, ${legs} legs, ${holds} holds, ${chain} chains (${mixed} mixed), ` +
  `${misses} missed frames (${stale} stale flags, ${past} stale past-point flags)`);
