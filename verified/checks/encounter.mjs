import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { openChooser } from "../chooser.mjs";

const {call} = openChooser(readFileSync("build/encounter.wasm"));
for (const h of [1999,2000,2001]) for (const g of [119,120,121]) {
  assert.equal(call("lowLimits",1,h,g), Number(h <= 2000));
  assert.equal(call("lowLimits",0,h,g), Number(g < 120));
}
let matched = 0, boundary = 0, geometricOnly = 0, modifiedOnly = 0;
const rows = execFileSync("build/encounter", {encoding:"utf8"}).trim().split("\n");
for (const line of rows) {
  const [x,y,u,w,h,z,l,k,panel,miss,seconds] = line.split(" ").map(Number);
  const [r,c,v] = call("metrics", Math.abs(x), Math.abs(y), Math.abs(u), Math.abs(w),
    Number(x*u < 0), Number(y*w < 0));
  assert.deepEqual([r,c,v], [x*x+y*y,Math.max(0,-x*u-y*w),u*u+w*w], line);
  const [n,q,b] = call("closest",r,c,v);
  if (v <= 25) assert.deepEqual([n,q,b,miss,seconds], [0,0,0,-1,-1]);
  else {
    assert.equal(n,36*c);
    assert.equal(q+c*c,r*v);
    assert.equal(b,v);
    assert(Math.abs(n/b - seconds) < 0.0002, line);
    assert(Math.abs(Math.sqrt(q/b)/100 - miss) < 0.000002, line);
  }

  const window = l ? k ? 20 : 15 : k ? 30 : 20;
  const d = l ? 400 : 3025, pass = l ? 2500 : 10000;
  const rate = h*z < 0 ? Math.abs(z) : 0;
  const vertical = !k || Math.abs(h) <= (l ? 600 : 800) || Math.abs(h)*60 < rate*window;
  const [flag,top,base] = call("advisoryTime", l,k,r,c,v,Math.abs(h),rate);
  // The integer products here fit exactly in Number on this test grid.
  const modified = vertical && (r <= d ||
    (36*(r-d) < c*window && r*v <= c*c + pass*v));
  assert.equal(flag, Number(modified), line);
  assert.deepEqual([top,base], modified && r > d ? [36*(r-d),c] : [0,1], line);
  if (modified !== (panel >= 0)) {
    assert(modified && r > d && r*v === pass*v+c*c, line);
    assert((x === 100 && y === 275) || (x === 50 && y === 125), line);
    boundary++;
  } else {
    if (modified) assert(Math.abs(top/base - panel) < 0.00001, line);
    matched++;
  }

  // Independent projection of the original signed vector over a closed interval.
  const time = v ? Math.min(window,Math.max(0,-36*(x*u+y*w)/v)) : 0;
  const distance2 = (x+u*time/36)**2 + (y+w*time/36)**2;
  const contact = call("reaches",r,c,v,d,window);
  assert.equal(contact, Number(distance2 <= d + 1e-9), line);
  if (vertical && contact && !modified) geometricOnly++;
  if (!contact && modified) modifiedOnly++;
}
assert.equal(boundary, 2);
assert.equal(matched, 11202);
assert(geometricOnly > 0 && modifiedOnly > 0);
for (const t of [20,21,30]) assert.equal(call("reaches",15625,15000,14400,3025,t),Number(t>=21));
console.log(`Encounters: ${matched} matched, ${boundary} exact pass boundaries, ` +
  `${geometricOnly} geometric only, ${modifiedOnly} modified tau only (including time boundaries)`);
