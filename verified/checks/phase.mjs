import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { openChooser } from "../chooser.mjs";

const {call} = openChooser(readFileSync("build/phase.wasm"));
const delta = (a,b) => call("tick32", a, b);
let flight, timer, prev, matched = 0, wind = 0, zero = 0, gaps = 0;
function reset(state, now) {
  flight = [state, state, 0, 0];
  timer = [0, 0];
  prev = now;
}
function step(now, i, g, h, danger) {
  const dt = delta(prev, now);
  prev = now;
  const [s,c,a,b] = flight;
  const speed = x => x < 0 ? 0 : 10*x+1;
  const fast = call("fastEnough", s, speed(i), speed(g), h+1, 500);
  const run = call("blindRun", b, dt, fast, h+1);
  const seen = call("evidence", s, speed(i), speed(g), h+1, fast, run);
  flight = [...call("confirmFlight", s,c,a,dt,seen), run];
  timer = call("watch", ...timer, dt, danger);
  return [flight[0], Number(timer[0] === 2)];
}
for (const line of execFileSync("build/phase", {encoding:"utf8"}).trim().split("\n")) {
  const [kind,...fields] = line.split(" ");
  const [a,b,c,d,e,f] = fields.map(Number);
  if (kind === "start") {
    if (!b) reset(0,a);
    const out = step((a+b) >>> 0, 60,-1,-1,1);
    assert.deepEqual(out, [b >= 10000 ? 2 : 0, Number(b >= 1000)], line);
    if (!a && b < 10000) {
      assert.deepEqual([c,d], [2,1], line);
      zero++;
    } else { assert.deepEqual(out, [c,d], line); matched++; }
  } else if (kind === "air") {
    if (!e) reset(a,0);
    const [actual] = step(e,b,c,d,0);
    if (actual === f) { matched++; continue; }
    // ALR-214 says "over 25 kt". The panel includes equality.
    assert(b === -1 && c === 25 && d > (a === 2 ? 5 : 200), line);
    assert(f === 2 && actual !== 2, line);
    wind++;
  } else if (kind === "watch") {
    if (a === 0xffffff00) reset(0,a);
    assert.equal(step(a,-1,-1,-1,b)[1], c, line);
    matched++;
  } else {
    assert.equal(kind,"gap");
    reset(0,1000);
    step(1000,-1,-1,-1,1);
    step(a ? 2000 : 1500,-1,-1,-1,a);
    assert.deepEqual([step(a ? 6000 : 2000,-1,-1,-1,1)[1], b], [0,1], line);
    gaps++;
  }
}
assert(zero === 8 && wind > 0 && gaps === 2);
console.log(`Phase: ${matched} matched, ${zero} clock-zero frames, ${wind} at 25 kt, ${gaps} interruptions`);
