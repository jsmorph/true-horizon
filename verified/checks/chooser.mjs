import {record} from "../runtime/record.mjs";
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {readFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {openChooser} from "../chooser.mjs";

const target = process.argv[2] === "full" ? "horizon" : "chooser";
const shadow = process.argv[2] === "shadow";
const folder = shadow || process.env.HORIZON_CAPTURE === "1" ? "dist" : "build";
const {choose} = openChooser(readFileSync(new URL(`../${folder}/${target}.wasm`, import.meta.url)), record(target));
const replay = [];

// 1a. Keep baseline and replacement histories independent throughout each trial.
const csv = execFileSync(fileURLToPath(new URL("../build/chooser", import.meta.url)),
  ["--vectors"], {encoding: "utf8", stdio: ["ignore", "pipe", "pipe"]});
const frames = new Map();
for (const line of csv.trim().split("\n").slice(1)) {
  const row = line.split(",");
  const key = row[0] + "/" + row[1];
  if (!frames.has(key)) frames.set(key, []);
  frames.get(key).push(row);
}
assert.equal(frames.size, 33);
const state = new Map();
let baseline = 0, missed = 0;
for (const group of frames.values()) {
  const [trial, time, omit] = group[0];
  const rows = group.map(row => ({id: +row[7]+1, marginFt: +row[9],
    surfaceRank: +row[10], lengthRank: +row[11]}));
  const exclude = omit === "-" ? 0 : rows[group.findIndex(r => r[8] === omit)].id;
  const result = choose(rows, +time, state.get(trial), exclude);
  state.set(trial, result);
  if (shadow) {
    const trialIndex = [...state.keys()].indexOf(trial);
    const baselineIndex = +group[0][13];
    replay.push([trialIndex, time, exclude, baselineIndex, ...result, rows.length,
      ...rows.flatMap(r => [r.id, r.marginFt])].join(" "));
  }
  const eligible = rows.filter(r => r.id !== exclude);
  const chosen = eligible.find(r => r.id === result[0]);
  assert.ok(chosen);
  baseline += +group[0][18];
  if (eligible.some(r => r.marginFt >= 0) && chosen.marginFt < 0) missed++;
}
assert.equal(baseline, 16, "Review changes to the upstream chooser or input fixtures");
assert.equal(missed, 0);
console.log(`Nonnegative alternative missed in ${frames.size} synthetic frames: firmware ${baseline}, Wasm ${missed}`);

const field = (id, ft) => ({id, marginFt: ft, surfaceRank: 1, lengthRank: 2});
const pair = [field(1, 20), field(2, 900)];
assert.deepEqual(choose(pair, 3999, [1,2,1000]), [1,2,1000]);
assert.deepEqual(choose(pair, 4000, [1,2,1000]), [2,0,0]);
assert.deepEqual(choose(pair, 4000, [1,2,5000]), [1,2,4000]);
assert.deepEqual(choose(pair, 1, [1,0,0], 1), [2,0,0]);
assert.deepEqual(choose([field(1,-0.01),field(2,0)], 42, [1,0,0]), [2,0,0]);
assert.deepEqual(choose([], 42, [1,2,10]), [0,0,0]);
assert.throws(() => choose([field(1,NaN)], 0));
assert.throws(() => choose([pair[0],pair[0]], 0));

if (shadow) {
  const check = fileURLToPath(new URL("../build/runtime/check", import.meta.url));
  execFileSync(check, {input: replay.join("\n") + "\n", stdio: ["pipe", "inherit", "inherit"]});
}
