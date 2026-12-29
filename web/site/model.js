// The cabin unit v2 in 3D, to turn and pull apart: hardware/cabin-unit-v2/showcase_model.py's file, drawn with WebGL 2
// and nothing else. index.html loads this when the model is first asked for. The unit's screen is the page's own panel,
// running. Millimetres: x to the pilot's right, y up, z towards the pilot.
//   const model = TrueHorizonModel.create(host, bytes, screenCanvas, { chosen: id => ..., pointed: id => ... })
const TrueHorizonModel = (() => {
"use strict";
// What can be pointed at: its name, a word under it, what it is, the groups of the file it is made of, and where its
// name goes from its middle, in pixels of a picture 1920 wide. `few`: named on a narrow screen too.
const PARTS = {
  shell: { name: "Case", sub: "printed", text: "The front and all four walls in one piece, printed in black PETG. The panel goes in from behind.", of: ["shell", "slider"], at: [14, -4], few: 1 },
  panel: { name: "7-inch display", sub: "ESP32-P4", text: "The CrowPanel: a 1024 × 600 touch screen with the computer on its back. What you see on it is the panel at the top of this page, still running.", of: ["panel"], at: [16, 172], few: 1 },
  sled: { name: "Sensor sled", text: "One plate carries every sensor board and every wire. Four screws hold it behind the panel.", of: ["sled", "sledscrews"], at: [-6, -40], few: 1 },
  motion: { name: "ISM330DHCX", sub: "motion", text: "Gyro and accelerometer. It draws the horizon.", of: ["motion"], at: [-30, -62] },
  baro: { name: "BMP580", sub: "pressure", text: "Cabin static pressure: the altimeter’s fallback when the pod is lost.", of: ["baro"], at: [6, -62] },
  gps: { name: "NEO-F10N", sub: "GPS", text: "Two-band GPS: position, track and groundspeed. The antenna screws straight onto it through the roof.", of: ["gps"], at: [10, 88] },
  adsb: { name: "ADSBee 1421", sub: "ADS-B", text: "Hears the position reports of other aircraft at 1090 MHz.", of: ["adsb"], at: [-40, -84] },
  compass: { name: "MMC5983MA", sub: "compass", text: "The compass, on a post of its own: as far as it can be from the bank and the speaker.", of: ["compass", "post", "lid"], at: [118, -8], few: 1 },
  gpsant: { name: "GPS antenna", text: "A helix for both GPS bands, steadied by an orange ring.", of: ["gpsant", "gpsring"], at: [104, -40] },
  adsbant: { name: "ADS-B antenna", text: "Cut for 1090 MHz.", of: ["adsbant", "adsbring"], at: [-118, -60] },
  wires: { name: "Wiring", sub: "one 24-pin plug", text: "Every sensor ends in one plug on the panel’s back. Blue: motion, pressure and compass. Green: GPS. Yellow: ADS-B.", of: ["wires", "spkwire"], at: [20, 104] },
  bay: { name: "Bank bay", text: "A closed room for the power bank, with vents. No wire runs through it.", of: ["bay", "bayscrews", "pluglid", "plug"], at: [-30, -96] },
  bank: { name: "Power bank", sub: "20,000 mAh", text: "Slides in from the side onto a plug inside. Take it out to charge it.", of: ["bank"], at: [-44, 100], few: 1 },
  speaker: { name: "Speaker", text: "Says the alerts, through slots in the cover.", of: ["speaker"], at: [-70, 58] },
  cover: { name: "Cover", sub: "printed", text: "The back, with vents over the bank. The orange latch keeps the bank in.", of: ["cover", "coverscrews", "latch"], at: [-150, -92], few: 1 },
};
// Where each group goes: first straight apart along the depth, then the small ones out where they can be seen.
const FIRST = { shell: [0, 0, 95], panel: [0, 0, 38], slider: [-22, 0, 38], post: [0, 46, 95], compass: [0, 66, 95], lid: [0, 88, 95],
  gpsring: [0, 34, 60], gpsant: [0, 52, 60], adsbring: [0, 34, 60], adsbant: [0, 46, 60], sled: [0, 0, -22], sledscrews: [0, 0, -44],
  motion: [0, 0, -52], baro: [0, 0, -52], gps: [0, 0, -52], adsb: [0, 0, -52], wires: [0, 0, -68], spkwire: [0, 0, -68], bay: [0, 0, -125],
  bank: [0, 0, -125], bayscrews: [0, 0, -150], plug: [0, 0, -140], pluglid: [0, 0, -150], speaker: [0, 0, -205], cover: [0, 0, -225],
  latch: [0, 0, -235], coverscrews: [0, 0, -245] };
const LAST = { shell: [40, -6, 300], panel: [0, 0, 120], slider: [-4, -6, 300], post: [40, 62, 300], compass: [40, 96, 300], lid: [40, 126, 300],
  gpsring: [0, 56, 120], gpsant: [0, 84, 120], adsbring: [0, 46, 120], adsbant: [0, 60, 120], sled: [0, 0, -12], sledscrews: [0, 0, -40],
  motion: [-26, 104, -50], baro: [6, 104, -50], gps: [74, 92, -50], adsb: [-60, 122, -50], wires: [0, -124, -30], spkwire: [-20, -46, -110],
  bay: [0, 0, -190], bank: [0, -124, -190], bayscrews: [0, 0, -225], plug: [-34, -6, -215], pluglid: [-20, 30, -235], speaker: [0, -66, -310],
  cover: [0, 0, -345], latch: [26, 0, -365], coverscrews: [0, 0, -380] };
// The boards sit on the sled's far side: they turn over on the way out, so their chips can be seen.
const TURNS = ["motion", "baro", "gps", "adsb"];
const LATE = { shell: 0, cover: 0, latch: .05, coverscrews: .02, lid: .05, compass: .1, post: .15, panel: .12, bay: .1, sled: .2 };
// Base colour (linear), roughness, metal.
const LOOK = { graphite: [.034, .037, .043, .46, 0], orange: [.76, .115, .008, .46, 0], white: [.8, .82, .82, .5, 0], glass: [.004, .004, .005, .08, 0],
  steel: [.56, .58, .6, .3, 1], gold: [.86, .6, .22, .28, 1], chip: [.03, .032, .038, .4, 0], black: [.034, .037, .043, .5, 0], rubber: [.03, .032, .038, .5, 0],
  pcb_red: [.42, .015, .018, .38, 0], pcb_black: [.03, .055, .11, .38, 0], wire_blue: [.02, .17, .68, .45, 0], wire_green: [.03, .36, .1, .45, 0],
  wire_yellow: [.8, .46, .015, .45, 0], red: [.75, .02, .02, .4, 0], bank: [.27, .29, .39, .36, .7] };
const SCREEN = { x: 154.21 / 2, y: 85.92 / 2, up: 59.4, out: .06 };

const clamp = (v, a = 0, b = 1) => Math.min(b, Math.max(a, v)), mix = (a, b, q) => a + (b - a) * q;
const ease = v => { v = clamp(v); return v * v * v * (v * (6 * v - 15) + 10); };
const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]], dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const unit = a => { const l = Math.hypot(...a) || 1; return [a[0] / l, a[1] / l, a[2] / l]; };
function times(a, b) {  // Column-major 4 x 4.
  const m = new Float32Array(16);
  for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) for (let k = 0; k < 4; k++) m[c * 4 + r] += a[k * 4 + r] * b[c * 4 + k];
  return m;
}
function looking(eye, at) {
  const z = unit(sub(eye, at)), x = unit(cross([0, 1, 0], z)), y = cross(z, x);
  return new Float32Array([x[0], y[0], z[0], 0, x[1], y[1], z[1], 0, x[2], y[2], z[2], 0, -dot(x, eye), -dot(y, eye), -dot(z, eye), 1]);
}
function where(group, apart) {
  const a = FIRST[group], b = LAST[group], t = apart * 3.3 - (LATE[group] ?? .3), p = ease(t / 1.4), q = ease((t - 1.1) / 1.9);
  return { moved: [0, 1, 2].map(i => mix(a[i] * p, b[i], q)), turn: TURNS.includes(group) ? Math.PI * q : 0 };
}

// ---- The file ----
function unpack(bytes) {
  const buffer = bytes.buffer.slice(bytes.byteOffset, bytes.byteOffset + bytes.byteLength);
  const size = new DataView(buffer).getUint32(0, true);
  let at = 4 + size;
  return JSON.parse(new TextDecoder().decode(new Uint8Array(buffer, 4, size))).map(([group, colour, nv, nt]) => {
    const steps = new Int16Array(buffer.slice(at, at + nv * 6)), codes = new Uint16Array(buffer.slice(at + nv * 6, at + nv * 6 + nt * 6));
    at += nv * 6 + nt * 6;
    const v = new Float32Array(nv * 3), f = new Uint32Array(nt * 3);
    for (let k = 0; k < 3; k++) for (let i = 0, n = 0; i < nv; i++) { n = (n + steps[k * nv + i]) << 16 >> 16; v[i * 3 + k] = n / 100; }
    for (let i = 0, high = 0; i < f.length; i++) { f[i] = high - codes[i]; if (f[i] === high) high++; }
    return { group, colour, v, f };
  });
}
// Flat faces stay flat and round ones smooth: each corner averages only the faces within 35 degrees of its own.
function smooth({ v, f }) {
  const n = f.length / 3, big = new Float32Array(n * 3), one = new Float32Array(n * 3), count = new Uint32Array(v.length / 3 + 1);
  for (let t = 0; t < n; t++) {
    const a = f[t * 3] * 3, b = f[t * 3 + 1] * 3, c = f[t * 3 + 2] * 3;
    const ax = v[b] - v[a], ay = v[b + 1] - v[a + 1], az = v[b + 2] - v[a + 2], bx = v[c] - v[a], by = v[c + 1] - v[a + 1], bz = v[c + 2] - v[a + 2];
    const x = ay * bz - az * by, y = az * bx - ax * bz, z = ax * by - ay * bx, l = Math.hypot(x, y, z) || 1;
    big[t * 3] = x; big[t * 3 + 1] = y; big[t * 3 + 2] = z;
    one[t * 3] = x / l; one[t * 3 + 1] = y / l; one[t * 3 + 2] = z / l;
  }
  for (const i of f) count[i + 1]++;
  for (let i = 1; i < count.length; i++) count[i] += count[i - 1];
  const next = count.slice(), faces = new Uint32Array(f.length), index = new Uint32Array(f.length), points = [], normals = [], made = new Map();
  for (let i = 0; i < f.length; i++) faces[next[f[i]]++] = i / 3 | 0;
  for (let i = 0; i < f.length; i++) {
    const t = (i / 3 | 0) * 3, p = f[i];
    let x = 0, y = 0, z = 0;
    for (let k = count[p]; k < count[p + 1]; k++) {
      const u = faces[k] * 3;
      if (one[t] * one[u] + one[t + 1] * one[u + 1] + one[t + 2] * one[u + 2] > .82) { x += big[u]; y += big[u + 1]; z += big[u + 2]; }
    }
    const l = Math.hypot(x, y, z) || 1, q = [Math.round(x / l * 127), Math.round(y / l * 127), Math.round(z / l * 127)];
    const key = p * 16777216 + (q[0] + 128) * 65536 + (q[1] + 128) * 256 + q[2] + 128;
    let at = made.get(key);
    if (at === undefined) {
      made.set(key, at = points.length / 3);
      points.push(v[p * 3], v[p * 3 + 1], v[p * 3 + 2]);
      normals.push(...q);
    }
    index[i] = at;
  }
  return { points, normals, index };
}
// The lines where two faces meet at more than 32 degrees, for the part that is chosen.
function edges({ v, f }) {
  const seen = new Map(), out = [], n = v.length / 3;
  const normal = t => { const p = k => [v[f[t + k] * 3], v[f[t + k] * 3 + 1], v[f[t + k] * 3 + 2]], a = p(0); return unit(cross(sub(p(1), a), sub(p(2), a))); };
  for (let t = 0; t < f.length; t += 3) {
    const m = normal(t);
    for (let k = 0; k < 3; k++) {
      const a = f[t + k], b = f[t + (k + 1) % 3], key = Math.min(a, b) * n + Math.max(a, b), other = seen.get(key);
      if (!other) seen.set(key, m);
      else if (dot(other, m) < .85) out.push(v[a * 3], v[a * 3 + 1], v[a * 3 + 2], v[b * 3], v[b * 3 + 1], v[b * 3 + 2]);
    }
  }
  return out;
}

// ---- The shaders ----
const HEAD = "#version 300 es\nprecision highp float;\nprecision highp int;\n";
const MOVE = `uniform vec3 moved; uniform vec4 spin;  // spin: the x and z it turns about, and the turn's sine and cosine.
vec3 turned(vec3 v) { return vec3(v.x * spin.w + v.z * spin.z, v.y, v.z * spin.w - v.x * spin.z); }
vec3 put(vec3 p) { vec3 m = vec3(spin.x, 0., spin.y); return turned(p - m) + m + moved; }
`;
const PLACE = HEAD + MOVE + `layout(location=0) in vec3 p; uniform mat4 seen; void main() { gl_Position = seen * vec4(put(p), 1.); }`;
const NOTHING = HEAD + `void main() {}`;
const FULL = HEAD + `void main() { vec2 p = vec2(gl_VertexID & 1, gl_VertexID >> 1) * 4. - 1.; gl_Position = vec4(p, 0., 1.); }`;
// Corners and gaps are darker: how much of what is round a point stands in front of it, from the depths alone.
const CREASE = HEAD + `uniform highp sampler2D depths; uniform vec4 lens; uniform vec2 size; out vec4 c;
vec3 at(vec2 uv) { float d = texture(depths, uv).r * 2. - 1., z = lens.w / (d + lens.z); return vec3((uv * 2. - 1.) * lens.xy * z, -z); }
void main() {
  vec2 uv = gl_FragCoord.xy / size;
  if (texture(depths, uv).r > .9999) { c = vec4(1.); return; }
  vec3 p = at(uv), n = normalize(cross(dFdx(p), dFdy(p)));
  float spin = fract(52.9829189 * fract(dot(gl_FragCoord.xy, vec2(.06711056, .00583715)))) * 6.2831853, sum = 0.;
  for (int i = 0; i < 16; i++) {
    float r = (float(i) + .5) / 16., a = spin + float(i) * 2.39996;
    vec2 o = vec2(cos(a), sin(a)) * r * 20. / (-p.z * lens.xy) * .5;
    vec3 v = at(uv + o) - p;
    float vv = dot(v, v);
    sum += max(0., dot(v, n) - .25) / (vv + 3.) * smoothstep(900., 200., vv);
  }
  c = vec4(vec3(clamp(1. - sum * .62, 0., 1.)), 1.);
}`;
const SOFTEN = HEAD + `uniform sampler2D from; out vec4 c; void main() { ivec2 p = ivec2(gl_FragCoord.xy); float s = 0.;
  for (int y = -2; y < 2; y++) for (int x = -2; x < 2; x++) s += texelFetch(from, clamp(p + ivec2(x, y), ivec2(0), textureSize(from, 0) - 1), 0).r; c = vec4(vec3(s / 16.), 1.); }`;
const BODY = HEAD + MOVE + `layout(location=0) in vec3 p; layout(location=1) in vec3 n; layout(location=2) in float m;
uniform mat4 seen, lit; out vec3 at, up; out vec4 inLight; flat out int what;
void main() { vec3 w = put(p); at = w; up = turned(n); what = int(m); inLight = lit * vec4(w + up * .35, 1.); gl_Position = seen * vec4(w, 1.); }`;
// Five soft lights set round the camera, as in render.py: a warm key that casts the shadow, a cold rim, a cold edge, a
// copper one from the right and a pale fill.
const LIGHTS = `uniform vec3 ways[5]; uniform vec3 eye;
const vec3 tint[5] = vec3[5](vec3(2.5, 2.25, 2.), vec3(1.3, 2.5, 3.9), vec3(.75, 1.1, 1.6), vec3(1.1, .55, .24), vec3(.42, .54, .68));
const float wide[5] = float[5](.10, .05, .09, .09, .16);
vec3 light(vec3 n, vec3 at, vec3 base, float rough, float metal, float shade, float crease) {
  vec3 v = normalize(eye - at), r = reflect(-v, n), soft = mix(vec3(.030, .040, .058), vec3(.085, .115, .17), n.y * .5 + .5) * crease, shine = vec3(.012, .017, .026);
  float facing = max(dot(n, v), 0.);
  for (int i = 0; i < 5; i++) {
    float s = i == 0 ? shade : mix(1., crease, .75), k = 1. / (rough * rough * .55 + wide[i]);
    soft += tint[i] * max(0., dot(n, ways[i]) * .85 + .15) * s * .36;
    shine += tint[i] * exp(k * (dot(r, ways[i]) - 1.) * 2.) * k * .055 * s;
  }
  vec3 f0 = mix(vec3(.04), base, metal);
  vec4 q = rough * vec4(-1., -.0275, -.572, .022) + vec4(1., .0425, 1.04, -.04);
  float g = min(q.x * q.x, exp2(-9.28 * facing)) * q.x + q.y;
  vec2 fg = vec2(-1.04, 1.04) * g + q.zw;
  return base * (1. - metal) * soft + shine * (f0 * fg.x + fg.y) * mix(1., crease, .6);
}
vec3 film(vec3 c) {  // Neutral: keeps the orange orange.
  float x = min(c.r, min(c.g, c.b)), o = x < .08 ? x - 6.25 * x * x : .04;
  c -= o;
  float peak = max(c.r, max(c.g, c.b));
  if (peak > .76) { float d = .24, to = 1. - d * d / (peak + d - .76); c *= to / peak; c = mix(c, vec3(to), 1. - 1. / (.15 * (peak - to) + 1.)); }
  return pow(max(c, 0.), vec3(1. / 2.2));
}`;
const FACE = HEAD + LIGHTS + `in vec3 at, up; in vec4 inLight; flat in int what; uniform vec4 looks[16]; uniform float metals[16]; uniform highp sampler2DShadow shadow; uniform sampler2D creases;
uniform vec2 size; uniform float dim; out vec4 c;
void main() {
  vec3 n = normalize(gl_FrontFacing ? up : -up), s = inLight.xyz / inLight.w * .5 + .5;
  float shade = 0., a = fract(52.9829189 * fract(dot(gl_FragCoord.xy, vec2(.06711056, .00583715)))) * 6.2831853;
  for (int i = 0; i < 8; i++) { float r = sqrt((float(i) + .5) / 8.) * .0024, t = a + float(i) * 2.39996; shade += texture(shadow, vec3(s.xy + vec2(cos(t), sin(t)) * r, s.z - .0012)); }
  float crease = texture(creases, gl_FragCoord.xy / size).r;
  vec3 x = light(n, at, looks[what].rgb, looks[what].a, metals[what], mix(.12, 1., shade / 8.), crease);
  x = film(x * 1.55);
  c = vec4(mix(x, vec3(dot(x, vec3(.3, .6, .1))) * vec3(.10, .15, .20) + vec3(.012, .022, .032), dim), 1.);
}`;
const GLASS = HEAD + LIGHTS + `in vec2 uv; in vec3 at; uniform sampler2D picture; uniform float dim; out vec4 c;
void main() { vec3 on = pow(texture(picture, uv).rgb, vec3(2.2)) * 1.12, x = film(on + light(vec3(0., 0., 1.), at, vec3(0.), .12, 0., 1., 1.) * .35);
  c = vec4(x * mix(1., .16, dim), 1.); }`;
const PANE = HEAD + `uniform mat4 seen; uniform vec3 moved; uniform vec4 pane; out vec2 uv; out vec3 at;
void main() { uv = vec2(gl_VertexID & 1, gl_VertexID >> 1); at = vec3((uv.x * 2. - 1.) * pane.x, pane.z + (1. - uv.y * 2.) * pane.y, pane.w) + moved; gl_Position = seen * vec4(at, 1.); }`;
const GROUND = HEAD + `uniform mat4 seen; out vec2 q; void main() { q = vec2(gl_VertexID & 1, gl_VertexID >> 1) * 2. - 1.; gl_Position = seen * vec4(q.x * 230., -2.1, -28. + q.y * 150., 1.); }`;
const POOL = HEAD + `in vec2 q; uniform float much; out vec4 c; void main() { float d = length(q * vec2(1.75, 1.95)); c = vec4(vec3(0.), much * .8 * smoothstep(1.7, .55, d)); }`;
const PLAIN = HEAD + `uniform vec4 colour; out vec4 c; void main() { c = vec4(colour.rgb * colour.a, colour.a); }`;

function create(host, bytes, screen, told = {}) {
  const canvas = document.createElement("canvas"), gl = canvas.getContext("webgl2", { antialias: true, alpha: true, powerPreference: "high-performance" });
  if (!gl) throw new Error("WebGL 2");
  const still = matchMedia("(prefers-reduced-motion: reduce)").matches;
  const program = (vs, fs) => {
    const p = gl.createProgram();
    for (const [kind, text] of [[gl.VERTEX_SHADER, vs], [gl.FRAGMENT_SHADER, fs]]) {
      const s = gl.createShader(kind);
      gl.shaderSource(s, text);
      gl.compileShader(s);
      if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(s));
      gl.attachShader(p, s);
    }
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(p));
    const at = {};
    for (let i = 0; i < gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS); i++) {
      const name = gl.getActiveUniform(p, i).name;
      at[name.replace("[0]", "")] = gl.getUniformLocation(p, name);
    }
    return { p, at };
  };
  const plain = program(PLACE, NOTHING), crease = program(FULL, CREASE), soften = program(FULL, SOFTEN), face = program(BODY, FACE);
  const glass = program(PANE, GLASS), ground = program(GROUND, POOL), line = program(PLACE, PLAIN);
  const empty = gl.createVertexArray();

  // ---- The parts, a buffer for each group ----
  const colours = Object.keys(LOOK), meshes = unpack(bytes), groups = {};
  for (const name of Object.keys(FIRST)) {
    const mine = meshes.filter(m => m.group === name), p = [], n = [], index = [];
    const low = [1e9, 1e9, 1e9], high = [-1e9, -1e9, -1e9];
    for (const m of mine) {
      const s = smooth(m), base = p.length / 3, what = colours.indexOf(m.colour);
      for (const x of s.points) p.push(x);
      for (let i = 0; i < s.normals.length; i += 3) n.push(s.normals[i], s.normals[i + 1], s.normals[i + 2], what);
      for (const i of s.index) index.push(i + base);
      for (let i = 0; i < m.v.length; i++) { low[i % 3] = Math.min(low[i % 3], m.v[i]); high[i % 3] = Math.max(high[i % 3], m.v[i]); }
    }
    const vao = gl.createVertexArray();
    gl.bindVertexArray(vao);
    const fill = (target, data) => { gl.bindBuffer(target, gl.createBuffer()); gl.bufferData(target, data, gl.STATIC_DRAW); };
    fill(gl.ARRAY_BUFFER, new Float32Array(p));
    gl.enableVertexAttribArray(0);
    gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 0, 0);
    fill(gl.ARRAY_BUFFER, new Int8Array(n));
    gl.enableVertexAttribArray(1);
    gl.vertexAttribPointer(1, 3, gl.BYTE, true, 4, 0);
    gl.enableVertexAttribArray(2);
    gl.vertexAttribPointer(2, 1, gl.BYTE, false, 4, 3);
    fill(gl.ELEMENT_ARRAY_BUFFER, new Uint32Array(index));
    groups[name] = { name, mine, vao, count: index.length, middle: low.map((x, i) => (x + high[i]) / 2), low, high, dim: 0, moved: [0, 0, 0], turn: 0, lines: null };
  }
  gl.bindVertexArray(null);
  for (const [id, part] of Object.entries(PARTS)) for (const g of part.of) groups[g].part = id;
  function linesOf(g) {
    if (!g.lines) {
      const all = g.mine.flatMap(edges), vao = gl.createVertexArray();
      gl.bindVertexArray(vao);
      gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
      gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(all), gl.STATIC_DRAW);
      gl.enableVertexAttribArray(0);
      gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 0, 0);
      g.lines = { vao, count: all.length / 3 };
    }
    return g.lines;
  }

  // ---- Textures and what is drawn into ----
  const texture = (filter, wrap = gl.CLAMP_TO_EDGE) => {
    const t = gl.createTexture();
    gl.bindTexture(gl.TEXTURE_2D, t);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, filter);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, filter);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, wrap);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, wrap);
    return t;
  };
  const target = (attach, t) => {
    const f = gl.createFramebuffer();
    gl.bindFramebuffer(gl.FRAMEBUFFER, f);
    gl.framebufferTexture2D(gl.FRAMEBUFFER, attach, gl.TEXTURE_2D, t, 0);
    if (attach === gl.DEPTH_ATTACHMENT) { gl.drawBuffers([gl.NONE]); gl.readBuffer(gl.NONE); }
    return f;
  };
  const SHADOW = 2048, shadowMap = texture(gl.LINEAR);
  gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_COMPARE_MODE, gl.COMPARE_REF_TO_TEXTURE);
  gl.texStorage2D(gl.TEXTURE_2D, 1, gl.DEPTH_COMPONENT24, SHADOW, SHADOW);
  const shadowInto = target(gl.DEPTH_ATTACHMENT, shadowMap);
  let half = null;
  function sized(w, h) {
    if (half && half.w === w && half.h === h) return;
    if (half) { half.t.forEach(t => gl.deleteTexture(t)); half.f.forEach(f => gl.deleteFramebuffer(f)); }
    const make = (format, filter) => { const t = texture(filter); gl.texStorage2D(gl.TEXTURE_2D, 1, format, w, h); return t; };
    const depth = make(gl.DEPTH_COMPONENT24, gl.NEAREST), a = make(gl.R8, gl.NEAREST), b = make(gl.R8, gl.LINEAR);
    half = { w, h, t: [depth, a, b], f: [target(gl.DEPTH_ATTACHMENT, depth), target(gl.COLOR_ATTACHMENT0, a), target(gl.COLOR_ATTACHMENT0, b)] };
  }
  const picture = texture(gl.LINEAR);
  gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR);
  const sharp = gl.getExtension("EXT_texture_filter_anisotropic");
  if (sharp) gl.texParameterf(gl.TEXTURE_2D, sharp.TEXTURE_MAX_ANISOTROPY_EXT, 8);
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, 1, 1, 0, gl.RGBA, gl.UNSIGNED_BYTE, new Uint8Array([4, 8, 12, 255]));

  // ---- What stands on the picture: the names, their lines and the bar ----
  const make = (tag, cls, text) => { const e = document.createElement(tag); if (cls) e.className = cls; if (text) e.textContent = text; return e; };
  const root = make("div", "m-view"), names = make("div", "m-names"), svg = document.createElementNS("http://www.w3.org/2000/svg", "svg");
  canvas.tabIndex = 0;
  canvas.setAttribute("role", "img");
  canvas.setAttribute("aria-label", "The v2 cabin unit in 3D, its screen running. Arrow keys turn it, plus and minus move closer and away. The slider below pulls it apart; the parts list names each part.");
  svg.setAttribute("class", "m-lines");
  svg.setAttribute("aria-hidden", "true");
  root.append(canvas, svg, names);
  host.append(root);
  const labels = Object.entries(PARTS).map(([id, part]) => {
    const b = make("button", "m-name" + (part.few ? "" : " m-more")), leader = document.createElementNS(svg.namespaceURI, "path"), spot = document.createElementNS(svg.namespaceURI, "circle");
    b.type = "button";
    b.tabIndex = -1;  // The parts list is how the keyboard reaches them.
    b.append(make("b", "", part.name));
    if (part.sub) b.append(make("span", "", part.sub));
    b.addEventListener("click", () => choose(id));
    b.addEventListener("pointerenter", () => point(id));
    b.addEventListener("pointerleave", () => point(null));
    spot.setAttribute("r", 2);
    svg.append(leader, spot);
    names.append(b);
    return { id, part, b, leader, spot, w: 0, h: 0, x: null, y: null };
  });

  // ---- The camera and what is chosen ----
  const HOME = { round: -126, up: 19, near: 1 }, view = { round: -52, up: 9, near: 1 }, want = { ...view };
  let apart = 0, wantApart = 0, chosen = null, pointed = null, full = false, touched = still, started = 0, shown = false, inView = false, running = 0, last = 0, pictureAt = 0, eye = [0, 0, 1], seen = null;
  function hot() { return pointed || chosen; }
  function choose(id) {
    chosen = id === chosen ? null : id;
    if (chosen && wantApart < .5) told.apart?.(wantApart = 1);  // Inside a closed case there is nothing to see.
    touched = true;
    told.chosen?.(chosen);
    wake();
  }
  function point(id) {
    if (id === pointed) return;
    pointed = id;
    told.pointed?.(id);
    wake();
  }
  function light() {
    for (const g of Object.values(groups)) g.wantDim = hot() && g.part !== hot() ? 1 : 0;
    root.classList.toggle("m-picked", !!hot());
    for (const l of labels) l.b.classList.toggle("on", l.id === hot());
  }

  // ---- Drawing ----
  function camera(aspect) {
    const p = ease(apart * 1.02), far = mix(990, 1400, p) + 60 * Math.sin(Math.PI * p), at = [mix(0, 14, p), mix(146, 103, p), mix(-28, -32, p)];
    // The width of the view holds what a 16:10 picture's does; on anything wider, the height.
    const across = Math.tan(16.7 * Math.PI / 180) * (aspect < 1.3 ? mix(.92, .8, p) : 1), x = aspect > 1.6 ? across * aspect / 1.6 : across, y = x / aspect;
    const a = view.round * Math.PI / 180, e = view.up * Math.PI / 180, d = (far + 170 * p * Math.max(0, Math.sin(a))) * view.near;  // From behind, the cover is near.
    eye = [at[0] + Math.cos(e) * Math.cos(a) * d, at[1] + Math.sin(e) * d, at[2] - Math.cos(e) * Math.sin(a) * d];
    const n = Math.max(30, d - 620), f = d + 620, q = (f + n) / (n - f), w = 2 * f * n / (n - f);
    seen = times(new Float32Array([1 / x, 0, 0, 0, 0, 1 / y, 0, 0, 0, 0, q, -1, 0, 0, w, 0]), looking(eye, at));
    return { a, lens: [x, y, q, w] };
  }
  function draw(now) {
    const box = canvas.getBoundingClientRect(), dpr = Math.min(devicePixelRatio || 1, 2);
    const w = Math.max(2, Math.round(box.width * dpr)), h = Math.max(2, Math.round(box.height * dpr));
    if (canvas.width !== w || canvas.height !== h) { canvas.width = w; canvas.height = h; }
    sized(Math.ceil(w / 2), Math.ceil(h / 2));
    for (const g of Object.values(groups)) Object.assign(g, where(g.name, apart));
    const { a, lens } = camera(w / h);
    // The lights keep their places round the camera: right of it, towards it, up.
    const near = [Math.cos(a), 0, -Math.sin(a)], right = [near[2], 0, -near[0]];
    const ways = [[-2.2, 2.2, 5], [1.4, -4.2, 3], [-4.8, -1.8, 2.2], [4.8, .6, 1.5], [.8, 5.6, 1.1]].map(([r, n, u]) => unit([right[0] * r + near[0] * n, u, right[2] * r + near[2] * n]));
    const middle = [0, 70, -20], reach = mix(230, 450, clamp(apart * 1.2)), from = middle.map((m, i) => m + ways[0][i] * 700);
    const lit = times(new Float32Array([1 / reach, 0, 0, 0, 0, 1 / reach, 0, 0, 0, 0, -1 / 600, 0, 0, 0, -700 / 600, 1]), looking(from, middle));
    const spin = (shader, g) => gl.uniform4f(shader.at.spin, g.middle[0], g.middle[2], Math.sin(g.turn), Math.cos(g.turn));
    const each = (shader, run) => { for (const g of Object.values(groups)) { gl.uniform3fv(shader.at.moved, g.moved); spin(shader, g); run?.(g); gl.bindVertexArray(g.vao); gl.drawElements(gl.TRIANGLES, g.count, gl.UNSIGNED_INT, 0); } };

    gl.enable(gl.DEPTH_TEST);
    gl.disable(gl.BLEND);
    gl.useProgram(plain.p);
    gl.bindFramebuffer(gl.FRAMEBUFFER, shadowInto);
    gl.viewport(0, 0, SHADOW, SHADOW);
    gl.clear(gl.DEPTH_BUFFER_BIT);
    gl.uniformMatrix4fv(plain.at.seen, false, lit);
    each(plain);
    gl.bindFramebuffer(gl.FRAMEBUFFER, half.f[0]);
    gl.viewport(0, 0, half.w, half.h);
    gl.clear(gl.DEPTH_BUFFER_BIT);
    gl.uniformMatrix4fv(plain.at.seen, false, seen);
    each(plain);

    gl.disable(gl.DEPTH_TEST);
    gl.bindVertexArray(empty);
    gl.activeTexture(gl.TEXTURE0);
    gl.useProgram(crease.p);
    gl.bindFramebuffer(gl.FRAMEBUFFER, half.f[1]);
    gl.bindTexture(gl.TEXTURE_2D, half.t[0]);
    gl.uniform4fv(crease.at.lens, lens);
    gl.uniform2f(crease.at.size, half.w, half.h);
    gl.drawArrays(gl.TRIANGLES, 0, 3);
    gl.useProgram(soften.p);
    gl.bindFramebuffer(gl.FRAMEBUFFER, half.f[2]);
    gl.bindTexture(gl.TEXTURE_2D, half.t[1]);
    gl.drawArrays(gl.TRIANGLES, 0, 3);

    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    gl.viewport(0, 0, w, h);
    gl.clearColor(0, 0, 0, 0);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    const standing = 1 - ease(apart * 4);
    if (standing > .01) {
      gl.useProgram(ground.p);
      gl.uniformMatrix4fv(ground.at.seen, false, seen);
      gl.uniform1f(ground.at.much, standing);
      gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
    }
    gl.disable(gl.BLEND);
    gl.enable(gl.DEPTH_TEST);
    gl.useProgram(face.p);
    gl.activeTexture(gl.TEXTURE1);
    gl.bindTexture(gl.TEXTURE_2D, shadowMap);
    gl.activeTexture(gl.TEXTURE0);
    gl.bindTexture(gl.TEXTURE_2D, half.t[2]);
    gl.uniform1i(face.at.shadow, 1);
    gl.uniform1i(face.at.creases, 0);
    gl.uniform2f(face.at.size, w, h);
    gl.uniformMatrix4fv(face.at.seen, false, seen);
    gl.uniformMatrix4fv(face.at.lit, false, lit);
    gl.uniform3fv(face.at.ways, ways.flat());
    gl.uniform3fv(face.at.eye, eye);
    gl.uniform4fv(face.at.looks, colours.flatMap(k => LOOK[k].slice(0, 4)));
    gl.uniform1fv(face.at.metals, colours.map(k => LOOK[k][4]));
    each(face, g => gl.uniform1f(face.at.dim, g.dim));

    // The screen: what the page's panel shows this moment.
    gl.bindVertexArray(empty);
    gl.bindTexture(gl.TEXTURE_2D, picture);
    if (now - pictureAt > 45 && screen.width) {
      pictureAt = now;
      gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, screen);
      gl.generateMipmap(gl.TEXTURE_2D);
    }
    gl.useProgram(glass.p);
    gl.uniformMatrix4fv(glass.at.seen, false, seen);
    gl.uniform3fv(glass.at.moved, groups.panel.moved);
    gl.uniform4f(glass.at.pane, SCREEN.x, SCREEN.y, SCREEN.up, SCREEN.out);
    gl.uniform3fv(glass.at.ways, ways.flat());
    gl.uniform3fv(glass.at.eye, eye);
    gl.uniform1f(glass.at.dim, groups.panel.dim);
    gl.enable(gl.CULL_FACE);
    gl.frontFace(gl.CW);
    gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
    gl.disable(gl.CULL_FACE);
    gl.frontFace(gl.CCW);

    const id = hot();
    if (id) {
      gl.enable(gl.BLEND);
      gl.depthFunc(gl.LEQUAL);
      gl.useProgram(line.p);
      gl.uniformMatrix4fv(line.at.seen, false, seen);
      gl.uniform4f(line.at.colour, .61, .89, 1, .5);
      for (const g of PARTS[id].of.map(k => groups[k])) {
        const l = linesOf(g), to = unit(sub(eye, g.middle.map((m, i) => m + g.moved[i])));
        gl.uniform3fv(line.at.moved, g.moved.map((m, i) => m + to[i] * .5));
        spin(line, g);
        gl.bindVertexArray(l.vao);
        gl.drawArrays(gl.LINES, 0, l.count);
      }
      gl.depthFunc(gl.LESS);
      gl.disable(gl.BLEND);
    }
    gl.bindVertexArray(null);
    write(box.width, box.height);
  }
  const onto = (p, w, h) => {
    const k = 1 / (seen[3] * p[0] + seen[7] * p[1] + seen[11] * p[2] + seen[15]);
    return [((seen[0] * p[0] + seen[4] * p[1] + seen[8] * p[2] + seen[12]) * k * .5 + .5) * w, (.5 - (seen[1] * p[0] + seen[5] * p[1] + seen[9] * p[2] + seen[13]) * k * .5) * h];
  };
  // The names, once the case is open: each beside its part in the first view, whose places are chosen by hand. Turned
  // away from it, in a column down each side, in the order of their parts, so none covers the unit or another.
  function write(w, h) {
    const open = clamp((apart - .72) / .2), narrow = w < 640, scale = Math.max(.44, Math.min(1.15, w / 1500));
    root.classList.toggle("m-narrow", narrow);
    const on = [];
    for (const l of labels) {
      const g = groups[l.part.of[0]], show = l.id === hot() ? Math.max(open, clamp(apart * 6)) : hot() || narrow && !l.part.few ? 0 : open;
      l.b.style.opacity = show;
      l.b.style.visibility = show > .02 ? "visible" : "hidden";
      l.leader.style.opacity = l.spot.style.opacity = show;
      if (show <= .02) { l.x = null; continue; }
      if (!l.w || l.narrow !== narrow) { l.w = l.b.offsetWidth; l.h = l.b.offsetHeight; l.narrow = narrow; }
      const [x, y] = onto(g.middle.map((m, i) => m + g.moved[i]), w, h);
      on.push({ l, x, y, tx: x + l.part.at[0] * scale, ty: y + l.part.at[1] * scale });
    }
    const off = Math.abs(((view.round - HOME.round + 540) % 360 + 360) % 360 - 180);
    if (on.length > 1 && (off > 16 || Math.abs(view.up - HOME.up) > 14 || Math.abs(view.near - 1) > .12)) {
      on.sort((a, b) => a.x - b.x);
      const half = on.length >> 1;
      for (const side of [on.slice(0, half), on.slice(half)]) {
        const left = side[0] === on[0], tall = side.reduce((n, o) => n + o.l.h, 0), top = 38, room = h - top - 8, gap = Math.min(26, Math.max(2, (room - tall) / Math.max(1, side.length - 1)));
        side.sort((a, b) => a.y - b.y);
        // Each as near its part's height as the ones above and below it leave room for.
        let y = top;
        for (const o of side) { o.ty = Math.max(y + o.l.h / 2, Math.min(o.y, h)); y = o.ty + o.l.h / 2 + gap; }
        let foot = h - 8;
        for (const o of [...side].reverse()) { o.ty = Math.min(o.ty, foot - o.l.h / 2); foot = o.ty - o.l.h / 2 - gap; o.tx = left ? o.l.w / 2 + 8 : w - o.l.w / 2 - 8; }
      }
    } else for (let pass = 0; pass < 6; pass++)
      for (let i = 0; i < on.length; i++) for (let k = i + 1; k < on.length; k++) {
        const a = on[i], b = on[k], dx = (a.l.w + b.l.w) / 2 + 8 - Math.abs(a.tx - b.tx), dy = (a.l.h + b.l.h) / 2 + 3 - Math.abs(a.ty - b.ty);
        if (dx <= 0 || dy <= 0) continue;
        const push = dy / 2 * (a.ty < b.ty ? -1 : 1);
        a.ty += push; b.ty -= push;
      }
    for (const { l, x, y, tx, ty } of on) {
      const X = clamp(tx, l.w / 2 + 6, w - l.w / 2 - 6), Y = clamp(ty, l.h / 2 + 34, h - l.h / 2 - 6), ease = l.x == null || still ? 1 : .3;
      l.x = l.x == null ? X : mix(l.x, X, ease);
      l.y = l.y == null ? Y : mix(l.y, Y, ease);
      if (Math.abs(l.x - X) + Math.abs(l.y - Y) > .3) moving = true;
      l.b.style.transform = `translate(${(l.x - l.w / 2).toFixed(1)}px, ${(l.y - l.h / 2).toFixed(1)}px)`;
      const inside = Math.abs(x - l.x) < l.w / 2 + 3 && Math.abs(y - l.y) < l.h / 2 + 3;
      const ex = clamp(x, l.x - l.w / 2 - 3, l.x + l.w / 2 + 3), ey = clamp(y, l.y - l.h / 2 - 1, l.y + l.h / 2 + 1);
      l.leader.setAttribute("d", inside ? "" : `M${x.toFixed(1)} ${y.toFixed(1)}L${ex.toFixed(1)} ${ey.toFixed(1)}`);
      l.spot.setAttribute("cx", x);
      l.spot.setAttribute("cy", y);
      if (inside) l.spot.style.opacity = 0;
    }
  }
  let moving = false;
  function step(now) {
    running = 0;
    if (!shown || !inView || document.hidden) return;
    const dt = Math.min(.05, (now - last) / 1000 || .016);
    last = now;
    moving = false;
    if (!started) started = now;
    const age = (now - started) / 1000;
    if (!touched) {  // Shown for the first time: a look at it whole, then it comes apart, then it sways a little.
      if (age > .9 && wantApart === 0) told.apart?.(wantApart = 1);
      const p = ease(age / 3.4), sway = clamp((age - 4) / 3);
      want.round = mix(-52, HOME.round, p) + Math.sin((age - 4) * .32) * 9 * sway;
      want.up = mix(9, HOME.up, p) + Math.sin((age - 4) * .21) * 2.5 * sway;
      Object.assign(view, want);
      moving = true;
    }
    const near = (a, b, rate, least) => { const d = b - a; if (Math.abs(d) < least) return b; moving = true; return a + d * (1 - Math.exp(-dt * rate)); };
    if (still) apart = wantApart;
    else if (apart !== wantApart) { const by = dt / 2.4; apart = Math.abs(wantApart - apart) <= by || sliding ? near(apart, wantApart, 14, .0008) : apart + Math.sign(wantApart - apart) * by; moving = true; }
    for (const k of ["round", "up", "near"]) view[k] = still ? want[k] : near(view[k], want[k], 12, k === "near" ? .0005 : .02);
    light();
    for (const g of Object.values(groups)) g.dim = still ? g.wantDim : near(g.dim, g.wantDim, 11, .01);
    draw(now);
    wake();  // The panel on its screen never stops.
  }
  function wake() { if (!running && shown && inView && !document.hidden) running = requestAnimationFrame(step); }

  // ---- Hands ----
  let sliding = false;
  const fingers = new Map();
  let pressed = null, gap = 0;
  function under(e) {  // The part under a pointer: the nearest its ray meets.
    const box = canvas.getBoundingClientRect(), x = (e.clientX - box.left) / box.width * 2 - 1, y = 1 - (e.clientY - box.top) / box.height * 2;
    if (!seen) return null;
    const m = invert(seen), at = z => { const w = m[3] * x + m[7] * y + m[11] * z + m[15]; return [0, 1, 2].map(i => (m[i] * x + m[4 + i] * y + m[8 + i] * z + m[12 + i]) / w); };
    const from = at(-1), ray = unit(sub(at(1), from));
    let best = Infinity, found = null;
    for (const g of Object.values(groups)) {
      const still = sub(from, g.moved), sin = Math.sin(g.turn), cos = Math.cos(g.turn), back = v => [v[0] * cos - v[2] * sin, v[1], v[2] * cos + v[0] * sin];
      const mid = [g.middle[0], 0, g.middle[2]], o = back(sub(still, mid)).map((x, i) => x + mid[i]), way = back(ray);
      let a = 0, b = Infinity;
      for (let i = 0; i < 3; i++) { const p = (g.low[i] - 1 - o[i]) / way[i], q = (g.high[i] + 1 - o[i]) / way[i]; a = Math.max(a, Math.min(p, q)); b = Math.min(b, Math.max(p, q)); }
      if (a > b || a > best) continue;
      for (const { v, f } of g.mine) for (let t = 0; t < f.length; t += 3) {
        const A = f[t] * 3, B = f[t + 1] * 3, C = f[t + 2] * 3;
        const e1x = v[B] - v[A], e1y = v[B + 1] - v[A + 1], e1z = v[B + 2] - v[A + 2], e2x = v[C] - v[A], e2y = v[C + 1] - v[A + 1], e2z = v[C + 2] - v[A + 2];
        const px = way[1] * e2z - way[2] * e2y, py = way[2] * e2x - way[0] * e2z, pz = way[0] * e2y - way[1] * e2x, d = e1x * px + e1y * py + e1z * pz;
        if (Math.abs(d) < 1e-9) continue;
        const sx = o[0] - v[A], sy = o[1] - v[A + 1], sz = o[2] - v[A + 2], u = (sx * px + sy * py + sz * pz) / d;
        if (u < 0 || u > 1) continue;
        const qx = sy * e1z - sz * e1y, qy = sz * e1x - sx * e1z, qz = sx * e1y - sy * e1x, w = (way[0] * qx + way[1] * qy + way[2] * qz) / d;
        if (w < 0 || u + w > 1) continue;
        const far = (e2x * qx + e2y * qy + e2z * qz) / d;
        if (far > 0 && far < best) { best = far; found = g.part; }
      }
    }
    return found;
  }
  function invert(m) {
    const a = [];
    for (let r = 0; r < 4; r++) a.push([m[r], m[4 + r], m[8 + r], m[12 + r], ...[0, 1, 2, 3].map(c => +(c === r))]);
    for (let c = 0; c < 4; c++) {
      let best = c;
      for (let r = c; r < 4; r++) if (Math.abs(a[r][c]) > Math.abs(a[best][c])) best = r;
      [a[c], a[best]] = [a[best], a[c]];
      const k = a[c][c];
      for (let i = 0; i < 8; i++) a[c][i] /= k;
      for (let r = 0; r < 4; r++) if (r !== c) { const q = a[r][c]; for (let i = 0; i < 8; i++) a[r][i] -= q * a[c][i]; }
    }
    const out = new Float32Array(16);
    for (let r = 0; r < 4; r++) for (let c = 0; c < 4; c++) out[c * 4 + r] = a[r][4 + c];
    return out;
  }
  function turn(round, up) {
    touched = true;
    want.round += round;
    want.up = clamp(want.up + up, -14, 80);
    wake();
  }
  function closer(by) { touched = true; want.near = clamp(want.near * by, .32, 1.35); wake(); }
  canvas.addEventListener("pointerdown", e => {
    if (e.pointerType === "mouse" && e.button !== 0) return;
    e.stopPropagation();
    canvas.setPointerCapture(e.pointerId);
    fingers.set(e.pointerId, [e.clientX, e.clientY]);
    pressed = fingers.size === 1 ? { x: e.clientX, y: e.clientY, moved: false } : null;
    if (fingers.size === 2) { const [a, b] = [...fingers.values()]; gap = Math.hypot(a[0] - b[0], a[1] - b[1]); }
    root.classList.add("m-held");
  });
  let looked = 0;
  canvas.addEventListener("pointermove", e => {
    const was = fingers.get(e.pointerId);
    if (!was) {
      if (e.pointerType === "mouse" && e.timeStamp - looked > 60) { looked = e.timeStamp; const id = under(e); canvas.style.cursor = id ? "pointer" : ""; point(id); }
      return;
    }
    e.stopPropagation();
    fingers.set(e.pointerId, [e.clientX, e.clientY]);
    if (fingers.size === 2) {
      const [a, b] = [...fingers.values()], now = Math.hypot(a[0] - b[0], a[1] - b[1]);
      if (gap) closer(gap / now);
      gap = now;
      return;
    }
    if (pressed && Math.hypot(e.clientX - pressed.x, e.clientY - pressed.y) > 5) { pressed.moved = true; point(null); }
    if (pressed?.moved) turn((was[0] - e.clientX) * .32, (e.clientY - was[1]) * .25);
  });
  for (const kind of ["pointerup", "pointercancel"]) canvas.addEventListener(kind, e => {
    if (!fingers.delete(e.pointerId)) return;
    e.stopPropagation();
    gap = 0;
    if (!fingers.size) root.classList.remove("m-held");
    if (kind === "pointerup" && pressed && !pressed.moved) { const id = under(e); if (id) choose(id); else if (chosen) choose(chosen); }
    pressed = null;
  });
  canvas.addEventListener("pointerleave", () => { if (!fingers.size) point(null); });
  // On the page the wheel scrolls it, as everywhere; a pinch, or the wheel at full size, comes closer.
  canvas.addEventListener("wheel", e => { if (!full && !e.ctrlKey) return; e.preventDefault(); closer(Math.exp(clamp(e.deltaY, -60, 60) * (e.ctrlKey ? .012 : .004))); }, { passive: false });
  canvas.addEventListener("dblclick", home);
  canvas.addEventListener("keydown", e => {
    const by = { ArrowLeft: [12, 0], ArrowRight: [-12, 0], ArrowUp: [0, 7], ArrowDown: [0, -7] }[e.key];
    if (by) turn(...by);
    else if (e.key === "+" || e.key === "=") closer(.86);
    else if (e.key === "-") closer(1.16);
    else if (e.key === "0" || e.key === "Home") home();
    else return;
    e.preventDefault();
    e.stopPropagation();
  });
  function home() {
    touched = true;
    want.round = HOME.round + 360 * Math.round((want.round - HOME.round) / 360);
    want.up = HOME.up;
    want.near = 1;
    if (chosen) choose(chosen);
    wake();
  }
  new IntersectionObserver(e => { inView = e[e.length - 1].isIntersecting; wake(); }).observe(root);
  new ResizeObserver(() => { for (const l of labels) l.x = null; wake(); }).observe(root);
  document.addEventListener("visibilitychange", wake);
  canvas.addEventListener("webglcontextlost", e => { e.preventDefault(); shown = false; told.lost?.(); });
  if (still) { wantApart = apart = 1; Object.assign(view, HOME); Object.assign(want, HOME); }
  return root.model = {
    root, parts: PARTS,
    show(on) { shown = on; if (!on) { point(null); } wake(); },
    full(on) { full = on; want.near = Math.max(want.near, on ? .32 : .6); wake(); },
    apart(v, dragging = false) { touched = true; sliding = dragging; wantApart = clamp(v); wake(); },
    get apartNow() { return wantApart; },
    choose, home,
    point(id) { pointed = id; wake(); },
    get chosen() { return chosen; },
    get showing() { return shown && inView && !document.hidden; },
    // For the checks: one frame now, in this state, whatever the clock says.
    hold(state) { touched = true; Object.assign(want, state.view || {}); Object.assign(view, want); if (state.apart != null) apart = wantApart = state.apart; light(); for (const g of Object.values(groups)) g.dim = g.wantDim; draw(performance.now()); },
  };
}
return { create, PARTS };
})();
