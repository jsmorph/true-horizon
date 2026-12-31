import assert from "node:assert/strict";
import { calls, frames } from "./reference.mjs";

const call = calls("director");
let nav = 0, vs = 0, path = 0;
const rows = frames("director");
for (const line of rows) {
  const [tag,...rest] = line.split(" ");
  const [a,b,c,d,e,f,g] = rest.map(Number);
  if (tag === "nav") {
    const turn = call("navTurn",10*a,10*b,1000+c);
    const target = (call("bankStep",turn,3600+10*d,200,10)-3600)/10;
    assert(Math.abs(target-e) < 0.0002,line);
    nav++;
  } else if (tag === "vs") {
    const flc = a === 3;
    const flown = b*e > 0 ? Math.abs(e) : 0;
    const capture = call("captureAlt",+flc,Math.abs(b),flc ? flown : c);
    assert.equal(f,capture ? 2 : a,line);
    let rate = 0;
    if (capture) {
      const cap = Math.max(500,flc ? flown : c);
      rate = Math.sign(b) * call("altitudeRate",Math.abs(b),cap);
    } else if (!flc) rate = (call("vsRate",+(b>0),c,d+5000)-10000)/2;
    assert.equal(rate,g,line);
    vs++;
  } else {
    assert.equal(tag,"path");
    assert.equal(call("pathRate",5000+b,5000+a)-5000,c,line);
    path++;
  }
}
assert.deepEqual([nav,vs,path],[4536,1560,54]);
console.log(`Director: ${nav} navigation, ${vs} VS/FLC, ${path} glidepath frames matched`);
