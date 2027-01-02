// Exercise the pinned IMU scheduler and decoder on the actual synthetic
// turn. Re-encode time and checksum for the consecutive-week test.
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {resolve} from "node:path";
import assert from "node:assert/strict";

const base = process.argv[2];
const moduleURL = p => pathToFileURL(resolve(base, "host", p));
const {schedule} = await import(moduleURL("schedule.mjs"));
const {decode} = await import(moduleURL("ubx.mjs"));
const turn = JSON.parse(readFileSync(resolve(base, "examples/turn.json")));
const gnss = {receiver:"A",boot:1,arm:turn.mounts.A,firstUs:1000000,periodUs:200000};
const frames = turn.packets.filter(p => p.receiver === gnss.receiver);
const pred = turn.predictions[0];
const pvt = frames.find(p => decode(p.ubx).type === "pvt");
const cases = [];
function run(name, origin, through, packets, times) {
  const trial = schedule({format:"synthetic-roll-v1",origin,gnss,durationUs:times.at(-1),
    recordedThroughUs:through,stepUs:5000,packets,samples:[]});
  const records = packets.map((p,id) => {
    const m = decode(p.ubx);
    assert(!m.error);
    return [m.type === "pvt" ? 2 : 3,p.week,m.towMs,p.receivedUs,+m.valid,id];
  });
  const expected = times.map(t => {
    const o = trial.observation(t);
    return {t, week:o.week, tow:o.towMs, decision:o.reason ?? "eligible",
            ids:o.reason ? null : o.packets};
  });
  cases.push({name,through,records,expected});
  return expected;
}
const origin = {week:pred.week,towMs:pred.towMs-1000};
for (const d of [249999,250000,250001]) {
  const t = pred.measuredUs;
  const out = run("duplicate+"+d,origin,t+300000,
    [...frames,{...pvt,receivedUs:t+d}],[t]);
  assert.equal(out[0].decision,d>250000 ? "eligible":"duplicate-packet");
  const closed = run("watermark+"+d,origin,t+d,frames,[t]);
  assert.equal(closed[0].decision,d<250000 ? "pending":"eligible");
}
function shifted(p,week,tow,offset) {
  const buf = Buffer.from(p.ubx,"hex");
  buf.writeUInt32LE(tow,6);
  let a=0,b=0;
  for (const v of buf.subarray(2,buf.length-2)) {a=(a+v)&255; b=(a+b)&255;}
  buf[buf.length-2]=a;
  buf[buf.length-1]=b;
  return {...p,week,receivedUs:p.receivedUs+offset,ubx:buf.toString("hex")};
}
const rollover = run("week-transition",{week:2450,towMs:604798800},1450000,[
  ...frames.map(p => shifted(p,2450,604799800,0)),
  ...frames.map(p => shifted(p,2451,0,200000))],[1000000,1200000]);
assert.deepEqual(rollover.map(o=>o.ids),[[1,0],[3,2]]);
console.log(JSON.stringify(cases,null,2));
