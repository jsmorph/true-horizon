import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { openChooser } from "../chooser.mjs";

const {call} = openChooser(readFileSync("build/alerts.wasm"));
const rule = (old,dt,valid,value,trip,clear,instant,delay) =>
  call("qualify",old,dt,+valid,value,trip,clear,instant,delay);
const gate = (x,hi,lo) => rule(0,0,true,x,hi,lo,0,0);
const settings = [[45,42,50],[25,23,30],[10,8,15]];
let old, prev, bank, fix, poses = 0, gaps = 0, frames = 0;
const histories = [{},{}], differences = [0,0];
const rows = execFileSync("build/alerts", {encoding:"utf8"}).trim().split("\n");
for (const line of rows) {
  const [tag,...rest] = line.split(" ");
  const [a,b,c,d,key] = rest.map(Number);
  if (tag === "pose") {
    const [roll,up,down] = [Math.abs(a),Math.max(0,b),Math.max(0,-b)];
    const warning = call("recovery",roll,+(a>0),gate(up,30,28),gate(Math.abs(b),80,75),
      gate(roll,60,58),gate(down,20,18),gate(roll,30,20),0);
    const [bank,high,low] = [roll,up,down].map((x,i) =>
      +(rule(0,0,true,x,...settings[i],1000) === 1001));
    const caution = call("flightCaution",0,0,high,bank,low,0);
    assert.equal(call("prefer",10*warning,caution), c, line);
    poses++;
  } else if (tag === "gap") {
    if (!b) old = prev = 0;
    old = rule(old,b-prev,b !== 500,settings[a][0]+1,...settings[a],1000);
    prev = b;
    assert.equal(old === 1001, b >= 2000, line);
    assert.equal(!!c, b >= 1000, line);
    if (!!c !== (old === 1001)) gaps++;
  } else {
    assert.equal(tag,"priority");
    const t = b;
    if (!t) {
      bank = fix = prev = 0;
      for (const h of histories) Object.assign(h,{id:0,since:0});
    }
    bank = rule(bank,t-prev,true,a >= 0 && t >= a && t < 2600 ? 50 : 0,...settings[0],1000);
    fix = rule(fix,t-prev,t < 3000,170,100,50,0,2000);
    prev = t;
    assert.deepEqual([+(fix===2001),+(bank===1001)], [c,d], line);
    // Panel uses a different ordering for live and retained causes.
    const stepWins = a === 2000 || a === 2100;
    const expected = a < 0 ? (t >= 2000 && t < 3000 ? 290 : 0) :
      stepWins ? (t >= 2000 && t < 3000 ? 290 : 0) : (t >= 1500 && t < 3500 ? 270 : 0);
    assert.equal(key,expected,line);
    for (const [policy,h] of histories.entries()) {
      const current = call("flightCaution",policy,c,0,d,0,0);
      const shown = call("displayCause",current,h.id,+(h.id === 270 || t < 3000),t-h.since);
      if (shown !== h.id) Object.assign(h,{id:shown,since:t});
      if (c && d) assert.equal(shown,policy ? 175 : 270,line);
      if ((shown === 175 || shown === 285 ? 290 : shown) !== key) differences[policy]++;
    }
    frames++;
  }
}
assert.deepEqual([poses,gaps,frames],[340,6,2004]);
assert(differences.every(n => n > 0));
console.log(`Alerts: ${poses} poses matched, ${gaps} missing-data differences, ${frames} priority frames, ` +
  `${differences[0]} table-order and ${differences[1]} early-step differences`);
