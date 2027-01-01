import {record} from "../runtime/record.mjs";
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {openCore} from "../host.mjs";

const folder = process.env.HORIZON_CAPTURE === "1" ? "dist" : "build";
const core = openCore(readFileSync(new URL(`../${folder}/horizon.wasm`, import.meta.url)), record("horizon"));
const {call, clearance, lookup, traffic} = core;
const test = (name, input, expected) => assert.deepEqual(call(name, ...input), expected, name);
const height = ft => 1048576 + 16*ft;

// 1b and 2c. The panel and Wasm each carry their own altitude state.
const reference = execFileSync(fileURLToPath(new URL("../build/reference", import.meta.url)),
  [], {encoding: "utf8"}).trim().split("\n");
assert.equal(reference.length, 8704);
let altitude = [0,0,0];
for (const line of reference) {
  const [name, ...fields] = line.split(" ");
  const args = fields.map(Number);
  const expected = args.pop();
  let actual;
  if (name === "altitude") {
    const [pod,cabin,now] = args;
    altitude = call(name,pod,cabin,...altitude,now);
    actual = altitude[0];
  } else {
    assert.ok(name === "escape" || name === "traffic");
    actual = name === "traffic" ? traffic(...args) : call(name,...args);
  }
  assert.equal(actual, expected, line);
}
console.log(`Matched ${reference.length} panel altitude, escape and traffic examples`);

assert.throws(() => call("passage", 1, 0, -1, 0, 1));

// 1b. Source return and escape priority.
test("altitude", [1,1,2,1,0,1999], [2,1,0]);
test("altitude", [1,1,2,1,0,2000], [1,1,0]);
test("altitude", [0,1,1,1,0,2000], [2,0,0]);
test("altitude", [1,0,2,0,0,50], [1,1,50]);
test("escape", [height(20),height(200),height(200),1,0], 3);
test("escape", [0,height(400),height(100),1,1], 0);
test("escape", [height(0),height(300),0,1,1], 0);
test("escape", [height(0),height(301),0,1,1], 2);
// 1c. Aircraft and performance.
const profile = [500,1400,1700,880,970,850,900,1000,1500,680,430,800,570,760];
test("profile", profile, 1);
test("profile", profile.with(1, 500), 0);
test("interpolate", [300,301,1,2,1], 301);
test("interpolate", [300,301,1,2,0], 300);
const rows = [[0,1100],[2000,1241],[4000,1400]];
assert.equal(lookup(rows, -1, true),1100);
assert.equal(lookup(rows, 1000, true),1171);
assert.equal(lookup(rows, 3000, false),1320);
assert.equal(lookup(rows, 4001, true),null);
assert.equal(lookup(rows, 4001, false),1400);
assert.throws(() => lookup(rows.toReversed(), 0, false));
test("runway", [1,12,1200,1,1100,500,250,1100], 1);
test("runway", [1,12,1200,0,1100,500,250,1100], 0);

// 2a, 2b, 2c and 4c. Margins, clearance, energy and encounters.
test("phase", [0,1,520,1000,999,1,0], 1);
test("phase", [0,1,520,1000,999,0,0], 0);
test("margins", [0,300,0], [0,250,4]);
test("margins", [0,300,1], [1,200,4]);
test("loss", [1000,4000], 4000+Math.ceil(400000000/196133));
test("glideBudget", [1000,100,50,100,650,200], [1,0]);
test("glideBudget", [1000,100,50,101,650,200], [0,7]);
const clear = {lower: 1300, upper: 1000, required: 300};
assert.equal(clearance([clear]), 1);
assert.equal(clearance([]), 0);
assert.equal(clearance([null, clear]), 0);
assert.equal(clearance([null, {...clear, lower:1299}, null]), 2);
test("costs", [100,90,60,970,50,1000],
  [Math.ceil(3569*60*10000/9700000),Math.ceil(1900*44271/1000000),250]);
test("windRate", [1000,0,1000,0,0,970], [1,Math.ceil(607612/970)]);
test("windRate", [1000,1,1000,0,0,970], [0,0]);
test("windRate", [1000,0,1000,980,0,970], [0,0]);
assert.equal(traffic(false, 135,0,-120,0,0,0), 0);
assert.equal(traffic(false, 120,0,-120,0,0,0), 1);
assert.equal(traffic(false, 120,0,-120,0,null,0), 0);
assert.equal(traffic(true, 20,0,0,0,601,-1803), 0);
assert.equal(traffic(true, 20,0,0,0,601,-1804), 1);

// 3a and 3b. Live causes, holds and guidance.
test("live", [0,1,1,1], 2);
test("live", [0,0,1,1], 3);
test("banner", [1,2,1,0,500], 1);
test("banner", [4,3,1,0,1999], 3);
test("banner", [4,3,1,0,2000], 4);
test("permissions", [1,0,0,1], [0,0,0,0]);
test("permissions", [2,5000,999,0], [1,0,0,1]);
test("permissions", [2,1200000,0,0], [0,0,0,0]);
test("lateral", [2,1,0,1000,1,1,0], [0,1,500]);
test("lateral", [2,1,500,500,1,1,0], [2,0,0]);
test("vertical", [1,0,1,0], 2);
test("vertical", [2,0,1,1], 2);

// 4a and 4b. Procedure and passage decisions.
test("sequenceLeg", [1,1,0,2,15,0], 1);
test("sequenceLeg", [1,1,1,2,0,200], 0);
test("fixFloor", [66,70000,68000], 68000);
test("fixFloor", [74,68000,70000], 70000);
test("minimums", [4,1,1,2,3], 0);
test("minimums", [2,0,1,0,3], 3);
test("passage", [1,1000,3000,1600,1700], 2);
test("passage", [1,1000,1599,1600,1700], 1);
test("passage", [0,1000,1599,1600,1700], 0);

// 5a, 5b and 5c. Selection, epochs, heading and projection.
test("attitude", [1,1,2,2999], 2);
test("attitude", [1,1,2,3000], 1);
test("epoch", [10,20,19,0,0], [10,0]);
test("epoch", [10,20,21,8,0], [10,0]);
test("epoch", [10,20,21,0,7], [20,1]);
test("rotate", [500,1,1000], 359500);
test("correctHeading", [359000,1000,1000000,1000000], [0,1]);
test("correctHeading", [359000,90000,1000000,1000000], [359000,0]);
test("project", [1,500,2,100], [1,1600]);

// 3c. Detector state across frames.
test("trafficLatch", [0,0,0,0,1], [1,0,0]);
test("trafficLatch", [1,0,0,1000,1], [2,0,1000]);
test("trafficLatch", [1,0,0,1501,1], [1,1501,1501]);
test("trafficLatch", [2,0,1000,5000,0], [0,0,0]);
test("pathCaution", [1,0,1,70,60,40,0,1,1,0,1999], [1,1,0]);
test("pathCaution", [1,0,1,70,60,40,0,1,1,0,2000], [2,1,0]);
test("pathCaution", [1,1,1,70,60,40,0,1,1,0,2000], [0,0,0]);
test("pathCaution", [1,0,1,39,60,40,0,1,2,0,2100], [0,1,0]);

// 4c. Coverage includes the entire requested extent.
const tile = (first, last, sample = clear) => ({first,last,sample});
assert.equal(core.coverage([tile(0,10), tile(9,20)], 20), 1);
assert.equal(core.coverage([tile(0,10), tile(11,20)], 20), 0);
assert.equal(core.coverage([tile(0,19)], 20), 0);
assert.equal(core.coverage([tile(0,20,null)], 20), 0);
assert.equal(core.coverage([tile(0,20,{...clear,lower:1299})], 20), 2);
assert.equal(core.coverage([], 0), 0);
console.log("Boundary cases passed for all 34 flight exports");

// The pinned fusion module estimates a pure roll. Use only samples already
// received at display time. No later state estimate is read for projection.
const imu = new URL("../.lake/packages/imu/", import.meta.url);
const opts = {cwd: imu, encoding: "utf8", maxBuffer: 32*1024*1024};
const input = execFileSync("python3", ["-B","checks/roll.py","--flex-speed","0"], opts);
const report = JSON.parse(execFileSync(process.execPath, ["roll.mjs","-","--json"], {...opts,input}));
const data = JSON.parse(input);
const digest = createHash("sha256").update(readFileSync(new URL("dist/fusion.wasm",imu))).digest("hex");
assert.equal(report.fusionSha256,digest);
assert.equal(report.stop,null);
assert.equal(report.trace.length,801);
assert.equal(data.stepUs,5000);
const stages = new Map(report.epochs.map(e => [e.measuredUs, e.stage]));
assert.equal(stages.size,11);
const truth = t => 15*Math.sin(t/1e6-2);
let worst = 0, lag = 0, projected = 0, framesUsed = 0;
for (const [i,row] of report.trace.entries()) {
  const {measuredUs:t, availableUs:n} = row;
  assert.equal(t, i*data.stepUs);
  assert.equal(n-t, 250000);
  if (i) {
    const o = stages.get(t) ?? 1;
    test("epoch", [t-data.stepUs,t,n,0,o], [t,o === 0 ? 2 : 1]);
  }
  const [w,x,y,z] = row.state.slice(6,10);
  const bank = Math.atan2(2*(y*z+w*x),1-2*(x*x+y*y))*180/Math.PI;
  worst = Math.max(worst, Math.abs(bank-truth(t)));
  if (n > data.durationUs) continue;
  let estimate = bank, error = 0;
  for (let j=i; j<n/data.stepUs; j++) {
    const sample = data.samples[j];
    assert.ok(sample.measuredUs === j*data.stepUs && sample.measuredUs <= sample.receivedUs &&
      sample.receivedUs <= n && sample.data[1] === 0 && sample.data[2] === 0);
    const rate = sample.data[0]*180/Math.PI;
    // For the analytic trace, |angular acceleration| <= 15 deg/s².
    // Left endpoint mean-rate error <= 37.5 mdeg/s plus <= 0.5 quantization.
    const [delta,bound] = call("project",Math.round(Math.abs(rate)*1000),data.stepUs,38,error);
    estimate += Math.sign(rate)*delta/1e6;
    error = bound;
  }
  assert.equal(error, 9525000);
  lag = Math.max(lag, Math.abs(bank-truth(n)));
  projected = Math.max(projected, Math.abs(estimate-truth(n)));
  assert.ok(Math.abs(estimate-truth(n)) <= Math.abs(bank-truth(t))+error/1e9+1e-9);
  framesUsed++;
}
assert.equal(framesUsed,751);
assert.ok(projected < lag);
console.log(`Pure roll (${framesUsed} projections), max errors in degrees: measured ${worst.toFixed(6)}, delayed ${lag.toFixed(6)}, projected ${projected.toFixed(6)}`);
