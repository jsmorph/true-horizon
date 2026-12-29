// A parsed log made ready to look at: its clock, its track, its text, its states, and the lanes it is drawn in.
// Names (events, actions, pages) come from the firmware by way of tools/logview.py; without them, numbers.

const KT = 1.943844, FT = 3.28084;
const GPS_EPOCH = Date.UTC(1980, 0, 6) / 1000, LEAP_SECONDS = 18;

export const wrap180 = (a) => ((a + 180) % 360 + 360) % 360 - 180;
const ok = (x) => x === x && x !== Infinity && x !== -Infinity;
const pressureFt = (hpa, inHg) => 145366.45 * (1 - Math.pow(hpa / (inHg * 33.8639), 0.190284));

/** Index of the last time <= t, or -1. */
export function before(times, t) {
  let lo = 0, hi = times.length - 1, at = -1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if (times[mid] <= t) { at = mid; lo = mid + 1; } else hi = mid - 1;
  }
  return at;
}

/** The value of a series at a time: its newest sample, if no older than `age` seconds. */
export function valueAt(series, t, age = 3) {
  const i = before(series.t, t);
  if (i < 0 || t - series.t[i] > age) return NaN;
  return series.v[i];
}

function column(log, type, field) {
  const rec = log.types[type];
  return rec && rec.count && rec.cols[field] ? { t: rec.cols.t, v: rec.cols[field] } : null;
}

function mapped(src, fn) {
  if (!src) return null;
  const v = new Float64Array(src.v.length);
  for (let i = 0; i < v.length; i++) v[i] = fn(src.v[i], i);
  return { t: src.t, v };
}

// The lanes of a log, and the views each is drawn in. Each lane has one unit and one axis; `wrap` marks bearings.
// A series is [record, field, name] or a derived key made in derive(); a fourth figure is the value from which
// the field says "none" (a receiver with no fix, a pod that has not answered).
export const VIEWS = [["overview", "Overview"], ["airspeed", "Airspeed"], ["altitude", "Altitude"], ["attitude", "Attitude"], ["heading", "Heading"],
  ["gps", "GPS"], ["traffic", "Traffic"], ["motion", "Motion"], ["pod", "Pod"], ["power", "Power"], ["system", "System"], ["added", "Added"]];
// The airspeed as the panel's tape reads it: the pod's, eased over this long (ShownSpeed, FlightScreen.h).
const SHOWN_SPEED_S = 0.5;
const LANES = [
  { id: "speed", in: "overview", title: "Speed", unit: "kt", series: [["AIR", "IAS", "Airspeed"], ["AIR", "GS", "Groundspeed"]] },
  { id: "ias", in: "airspeed", title: "Airspeed", unit: "kt", series: [["AIR", "IAS", "As the pod sends it"], ["@", "iasShown", "As the tape reads it"], ["AIR", "GS", "Groundspeed"]] },
  { id: "iasgs", in: "airspeed", title: "Airspeed less groundspeed", unit: "kt", zero: true, series: [["@", "iasgs", "Difference"]] },
  { id: "podsig", in: "pod", title: "Pod signal", unit: "dBm", series: [["@", "podSignal", "At the panel"]] },
  { id: "pod", in: "pod", title: "Pod answer", unit: "ms", series: [["POD", "Rtt", "Round trip"], ["POD", "Age", "Age", 65000]] },
  { id: "pitot", in: "airspeed pod", title: "Pitot pressure", unit: "Pa", series: [["POD", "Diff", "Pod"]] },
  { id: "alt", in: "overview altitude", title: "Altitude", unit: "ft", series: [["AIR", "Alt", "Shown"], ["@", "gpsAlt", "GPS"]] },
  { id: "static", in: "altitude", title: "Static sources less GPS", unit: "ft", zero: true, series: [["@", "cabinLessGps", "Cabin"], ["@", "podLessGps", "Pod"]] },
  { id: "vs", in: "altitude", title: "Vertical speed", unit: "ft/min", zero: true, series: [["AIR", "VS", "Shown"]] },
  { id: "temp", in: "airspeed", title: "Temperature", unit: "°C", series: [["ENV", "CTmp", "Cabin"], ["ENV", "PTmp", "Pod"], ["ENV", "OAT", "Outside"]] },
  { id: "att", in: "overview attitude", title: "Attitude", unit: "°", zero: true, series: [["ATT", "Roll", "Roll"], ["ATT", "Pitch", "Pitch"]] },
  { id: "hdg", in: "overview heading", title: "Heading", unit: "°", wrap: true, series: [["HDG", "Hdg", "Heading, magnetic"], ["GPS", "GCrs", "GPS track, true"]] },
  { id: "hdgerr", in: "heading", title: "Heading less GPS heading", unit: "°", zero: true, series: [["@", "hdgLessGps", "Difference"]] },
  { id: "magacc", in: "heading", title: "Compass error, its own estimate", unit: "°", series: [["MAG", "Acc", "Error"]] },
  { id: "magfield", in: "heading", title: "Field against the model", unit: "%", series: [["MAG", "HRat", "Level"], ["MAG", "VRat", "Upright"]] },
  { id: "turn", in: "attitude", title: "Turn rate", unit: "°/s", zero: true, series: [["ATT", "Turn", "Gyro"]] },
  { id: "slip", in: "attitude", title: "Slip", unit: "°", zero: true, series: [["ATT", "Slip", "Ball"]] },
  { id: "g", in: "attitude", title: "Load", unit: "G", series: [["ATT", "G", "Load"]] },
  { id: "sats", whole: true, in: "gps", title: "Satellites", unit: "", series: [["GPS", "NSats", "Used"], ["@", "satsInView", "In view"]] },
  { id: "signal", in: "gps", title: "Signal, the four strongest", unit: "dBHz", series: [["SKY", "C1", "First"], ["SKY", "C2", "Second"], ["SKY", "C3", "Third"], ["SKY", "C4", "Fourth"]] },
  { id: "tone", whole: true, in: "gps", title: "Interference at the antenna", unit: "of 255", series: [["RF", "J1", "L1"], ["RF", "J5", "L5"]] },
  { id: "noise", whole: true, in: "gps", title: "Noise at the antenna", unit: "", series: [["RF", "N1", "L1"], ["RF", "N5", "L5"]] },
  { id: "gpsacc", in: "gps", title: "GPS accuracy", unit: "m", series: [["GPS", "HAcc", "Across", 1e5], ["GPS", "VAcc", "Up", 1e5]] },
  { id: "gpsspd", in: "gps", title: "GPS speed", unit: "kt", series: [["@", "gpsKt", "Over the ground"]] },
  { id: "range", in: "pod", title: "Laser range", unit: "m", series: [["POD", "Range", "Range"]] },
  { id: "near", in: "traffic", title: "Nearest aircraft", unit: "NM", series: [["TRFS", "Near", "Nearest"]] },
  { id: "craft", whole: true, in: "traffic", title: "Aircraft heard", unit: "", series: [["TRFS", "Air", "Heard"], ["TRFS", "Plcd", "With a place"]] },
  { id: "rxframes", whole: true, in: "traffic", title: "Receiver", unit: "a second", series: [["TRFS", "Hrd", "Frames"], ["TRFS", "Good", "Good"]] },
  { id: "acc", in: "motion", title: "Acceleration", unit: "m/s²", zero: true, series: [["IMU", "AccX", "X"], ["IMU", "AccY", "Y"], ["IMU", "AccZ", "Z"]] },
  { id: "gyr", in: "motion", title: "Turning", unit: "°/s", zero: true, series: [["IMU", "GyrX", "X"], ["IMU", "GyrY", "Y"], ["IMU", "GyrZ", "Z"]] },
  { id: "mag", in: "motion heading", title: "Magnetic field", unit: "µT", zero: true, series: [["IMU", "MagX", "X"], ["IMU", "MagY", "Y"], ["IMU", "MagZ", "Z"]] },
  { id: "volt", in: "power", title: "Battery", unit: "V", series: [["@", "batteryVolt", "At the board"]] },
  { id: "pct", whole: true, in: "power", title: "Battery left", unit: "%", series: [["BAT", "Pct", "Its own figure"]] },
  { id: "chip", in: "power system", title: "Processor temperature", unit: "°C", series: [["HLTH", "ChpT", "Chip"]] },
  { id: "frames", in: "system", title: "Display", unit: "Hz", series: [["PERF", "FPS", "Frames"]] },
  { id: "frame", in: "system", title: "Frame times", unit: "ms", series: [["PERF", "Draw", "Draw"], ["PERF", "Worst", "Worst frame"], ["PERF", "Step", "Loop step"], ["PERF", "WMax", "Card write"]] },
  { id: "heap", in: "system", title: "Memory free", unit: "B", series: [["PERF", "Heap", "Heap"], ["PERF", "Big", "Largest piece"]] },
];

function derive(log) {
  const d = {};
  const battery = log.types.BAT;
  if (battery && battery.count) d.batteryVolt = { t: battery.cols.t, v: Float64Array.from(battery.cols.Volt, (v, i) => (v > 1 && battery.cols.St[i] > 1 ? v : NaN)) };  // With none connected the charger's own voltage is read.
  else {
    // Before the battery had a record of its own, a note said its voltage now and then.
    const notes = log.types.MSG, t = [], v = [];
    if (notes) for (let i = 0; i < notes.count; i++) {
      const got = /BATTERY (?!No).*cell_mv=(\d+)/.exec(notes.cols.Message[i]);
      if (got && Number(got[1]) > 1000) { t.push(notes.cols.t[i]); v.push(got[1] / 1000); }
    }
    if (t.length) d.batteryVolt = { t: Float64Array.from(t), v: Float64Array.from(v) };
  }
  const air = log.types.AIR, gps = log.types.GPS, env = log.types.ENV, hdg = log.types.HDG;
  if (air && air.count) {
    const { IAS, GS } = air.cols;
    d.iasgs = { t: air.cols.t, v: Float64Array.from(IAS, (ias, i) => (ok(ias) && ok(GS[i]) && GS[i] > 5 ? ias - GS[i] : NaN)) };
    // As the tape reads it: eased, and taken as it is from nothing, to nothing and after a second and a half
    // without one, as the panel does and as tools/blackbox.py shown_speed() does. The log keeps the pod's alone.
    const shown = new Float64Array(IAS.length), t = air.cols.t;
    let kt = NaN, at = 0;
    for (let i = 0; i < IAS.length; i++) {
      const live = IAS[i];
      kt = !ok(live) || !ok(kt) || live <= 0 || kt <= 0 || t[i] - at > 1.5 ? live : kt + (1 - Math.exp(-(t[i] - at) / SHOWN_SPEED_S)) * (live - kt);
      at = t[i];
      shown[i] = kt;
    }
    d.iasShown = { t, v: shown };
  }
  // The pod's signal: 0 says none was read (and every log from before the field has none).
  const pod = log.types.POD;
  if (pod && pod.count && pod.cols.Sig) d.podSignal = { t: pod.cols.t, v: Float64Array.from(pod.cols.Sig, (v) => (v < 0 ? v : NaN)) };
  if (gps && gps.count) {
    const { Status, Alt, VAcc } = gps.cols;
    d.gpsAlt = { t: gps.cols.t, v: Float64Array.from(Alt, (m, i) => (Status[i] >= 3 && ok(m) ? m * FT : NaN)) };
    d.gpsKt = { t: gps.cols.t, v: Float64Array.from(gps.cols.Spd, (v, i) => (Status[i] >= 3 && ok(v) ? v * KT : NaN)) };
    if (env && env.count && air && air.count) {
      // Each static source's altitude at the altimeter's setting, less GPS altitude (as tools/blackbox.py drive).
      const baro = { t: air.cols.t, v: air.cols.Baro };
      const gpsAlt = { t: gps.cols.t, v: Float64Array.from(Alt, (m, i) => (Status[i] >= 3 && VAcc[i] < 10 ? m * FT : NaN)) };
      const less = (prs) => Float64Array.from(prs, (hpa, i) => {
        const t = env.cols.t[i], setting = valueAt(baro, t), g = valueAt(gpsAlt, t, 1.5);
        return ok(hpa) && hpa > 300 && setting > 20 && ok(g) ? pressureFt(hpa, setting) - g : NaN;
      });
      d.cabinLessGps = { t: env.cols.t, v: less(env.cols.CPrs) };
      d.podLessGps = { t: env.cols.t, v: less(env.cols.PPrs) };
    }
  }
  const sky = log.types.SKY;
  if (sky && sky.count && sky.cols.GV) {
    const c = sky.cols, seen = ["GV", "EV", "BV", "SV", "OV"].filter((k) => c[k]);
    d.satsInView = { t: c.t, v: Float64Array.from(c.t, (_, i) => seen.reduce((n, k) => n + c[k][i], 0)) };
  }
  if (hdg && hdg.count && hdg.cols.GHdg) {
    const { Hdg, GHdg } = hdg.cols;
    d.hdgLessGps = { t: hdg.cols.t, v: Float64Array.from(Hdg, (h, i) => (ok(h) && ok(GHdg[i]) ? wrap180(h - GHdg[i]) : NaN)) };
  }
  return d;
}

function hasData(series) {
  if (!series) return false;
  for (let i = 0; i < series.v.length; i++) if (ok(series.v[i])) return true;
  return false;
}

/** Runs of equal value in a column, as [{t0, t1, value}], closing each at the next record or the log's end. */
function runs(times, values, end, maxGap = Infinity) {
  const out = [];
  for (let i = 0; i < times.length; i++) {
    const last = out[out.length - 1];
    if (last && last.value === values[i] && times[i] - last.t1 <= maxGap) { last.t1 = times[i]; continue; }
    if (last && times[i] - last.t1 <= maxGap) last.t1 = times[i];
    out.push({ t0: times[i], t1: times[i], value: values[i] });
  }
  if (out.length && end - out[out.length - 1].t1 <= maxGap) out[out.length - 1].t1 = end;
  return out;
}

// Magnitude: one hue, dark to light on a dark map. Polarity: blue and red about a grey middle.
const SEQUENTIAL = ["#1757ac", "#2370cd", "#338ced", "#6aabf1", "#9dc8f7", "#cce3fd", "#f3f8ff"];
const DIVERGING = ["#338ced", "#5f9fe6", "#8fb3d9", "#8a8f96", "#dc9a95", "#e77a76", "#eb6263"];
/** The colours of a track by a series: its value at each fix, and the bin each value falls in. */
export function trackScale(k, s, lane) {
  const values = new Float64Array(k.t.length), sorted = [];
  for (let i = 0; i < k.t.length; i++) { values[i] = valueAt(s, k.t[i], s.age ?? 3); if (ok(values[i])) sorted.push(values[i]); }
  if (!sorted.length) return null;
  sorted.sort((a, b) => a - b);
  // The scale runs between the 2nd and 98th hundredths, so one wild sample does not flatten the rest.
  let lo = sorted[Math.floor(sorted.length * 0.02)], hi = sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * 0.98))];
  const diverging = Boolean(lane?.zero) && lo < 0 && hi > 0;
  if (diverging) { const m = Math.max(-lo, hi); lo = -m; hi = m; }
  if (hi - lo < 1e-9) hi = lo + 1;
  const ramp = diverging ? DIVERGING : SEQUENTIAL;
  const bin = (v) => (ok(v) ? Math.min(ramp.length - 1, Math.max(0, Math.floor((v - lo) / (hi - lo) * ramp.length))) : -1);
  return { values, lo, hi, ramp, bin, diverging };
}

const milesApart = (lat, lon, lat2, lon2) => Math.hypot((lat2 - lat) * 60, wrap180(lon2 - lon) * 60 * Math.cos(lat * Math.PI / 180));

/** An aircraft's height as the panel writes it: hundreds of feet against ours, or its own without ours. */
export function relativeText(p) {
  const arrow = p.rate >= 500 ? "↑" : p.rate <= -500 ? "↓" : "";
  if (ok(p.relativeFt)) {
    const h = Math.round(p.relativeFt / 100);
    return `${h < 0 ? "−" : h > 0 ? "+" : ""}${String(Math.abs(h)).padStart(2, "0")}${arrow}`;
  }
  return ok(p.alt) ? `${(Math.round(p.alt / 100) * 100).toLocaleString()} ft${arrow}` : "";
}

/** The aircraft heard: each with its reports, and where it came closest to us. Heights are pressure altitude. */
function readTraffic(T, usAt, ourPressureFt) {
  const rec = T.TRFC, by = new Map();
  if (!rec || !rec.count) return [];
  const c = rec.cols;
  for (let i = 0; i < rec.count; i++) {
    let a = by.get(c.ICAO[i]);
    if (!a) by.set(c.ICAO[i], a = { icao: c.ICAO[i], hex: c.ICAO[i].toString(16).toUpperCase().padStart(6, "0"), call: "", squawk: "", ours: false, alerted: false,
      t: [], lat: [], lon: [], alt: [], rate: [], kt: [], track: [], flags: [], sig: [], closest: null, low: Infinity, high: -Infinity });
    const f = c.Flg[i], placed = f & 2;
    a.t.push(c.t[i]); a.lat.push(placed ? c.Lat[i] : NaN); a.lon.push(placed ? c.Lng[i] : NaN);
    a.alt.push(f & 4 ? c.PAlt[i] : NaN); a.track.push(f & 8 ? c.Trk[i] : NaN); a.kt.push(f & 16 ? c.GS[i] : NaN); a.rate.push(f & 32 ? c.VRat[i] : NaN);
    a.sig.push(c.Sig[i]); a.flags.push(f);
    if (f & 64) a.ours = true;
    if (f & 128) a.alerted = true;
    if (f & 4) { a.low = Math.min(a.low, c.PAlt[i]); a.high = Math.max(a.high, c.PAlt[i]); }
    const us = placed ? usAt(c.t[i]) : null;
    if (us) {
      const nm = milesApart(us.lat, us.lon, c.Lat[i], c.Lng[i]);
      if (!a.closest || nm < a.closest.nm) a.closest = { t: c.t[i], nm, relativeFt: (f & 4 ? c.PAlt[i] : NaN) - ourPressureFt(c.t[i]) };
    }
  }
  if (T.TRFN) for (let i = 0; i < T.TRFN.count; i++) {
    const a = by.get(T.TRFN.cols.ICAO[i]);
    if (!a) continue;
    a.call = T.TRFN.cols.Call[i].trim() || a.call;
    a.squawk = T.TRFN.cols.Sqk[i].toString(8).padStart(4, "0");
  }
  return [...by.values()].sort((p, q) => (p.ours - q.ours) || (p.closest?.nm ?? 1e9) - (q.closest?.nm ?? 1e9));
}

export function buildSession(log, names = {}) {
  const T = log.types;
  let t0 = Infinity, t1 = -Infinity;
  for (const [name, rec] of Object.entries(T)) {
    if (!rec.count || !rec.cols.t || ["UNIT", "MULT", "FMTU"].includes(name)) continue;
    const t = rec.cols.t;
    for (let i = 0; i < t.length; i++) { if (t[i] < t0) t0 = t[i]; if (t[i] > t1) t1 = t[i]; }
  }
  if (!(t1 > t0)) { t0 = 0; t1 = 1; }

  // UTC of time 0, from the first GPS record with a week (GMS is the receiver's time of week, in ms).
  let utc0 = null;
  const gps = T.GPS;
  if (gps) {
    for (let i = 0; i < gps.count; i++) {
      if (gps.cols.GWk[i]) {
        utc0 = GPS_EPOCH + gps.cols.GWk[i] * 604800 + gps.cols.GMS[i] / 1000 - LEAP_SECONDS - gps.cols.t[i];
        break;
      }
    }
  }

  // The track: every fix the receiver vouched for.
  const track = { t: [], lon: [], lat: [], alt: [], spd: [], crs: [] };
  if (gps) {
    const c = gps.cols;
    for (let i = 0; i < gps.count; i++) {
      if (c.Status[i] >= 3 && c.HAcc[i] < 50 && (c.Lat[i] !== 0 || c.Lng[i] !== 0)) {
        track.t.push(c.t[i]); track.lon.push(c.Lng[i]); track.lat.push(c.Lat[i]);
        track.alt.push(c.Alt[i]); track.spd.push(c.Spd[i] * KT); track.crs.push(c.GCrs[i]);
      }
    }
  }
  /** Where we were: between two fixes, or the last for up to a minute; null when it is not known. */
  const usAt = (t) => {
    const k = track, i = Math.max(0, before(k.t, t));
    if (!k.t.length || Math.abs(t - k.t[i]) > 60) return null;
    let lat = k.lat[i], lon = k.lon[i];
    if (i + 1 < k.t.length && t > k.t[i] && k.t[i + 1] - k.t[i] < 3) {
      const f = (t - k.t[i]) / (k.t[i + 1] - k.t[i]);
      lat += (k.lat[i + 1] - lat) * f; lon += (k.lon[i + 1] - lon) * f;
    }
    let nose = k.spd[i] > 3 ? k.crs[i] : NaN;
    if (!ok(nose) && T.ATT?.count) nose = valueAt({ t: T.ATT.cols.t, v: T.ATT.cols.Yaw }, t, 2);
    return { lat, lon, nose };
  };
  // Our pressure altitude: the cabin's static, or the pod's.
  const ourPressureFt = (t) => {
    for (const f of ["CPrs", "PPrs"]) {
      const hpa = T.ENV?.count ? valueAt({ t: T.ENV.cols.t, v: T.ENV.cols[f] }, t) : NaN;
      if (ok(hpa) && hpa > 300) return pressureFt(hpa, 29.92126);
    }
    return NaN;
  };
  const traffic = readTraffic(T, usAt, ourPressureFt);
  /** The aircraft heard at a time, each carried on along its track from its last report as the panel does. */
  const trafficAt = (t) => {
    const out = [], us = usAt(t), our = ourPressureFt(t);
    for (const a of traffic) {
      if (a.ours) continue;
      const i = before(a.t, t);
      if (i < 0 || t - a.t[i] > 15 || !ok(a.lat[i])) continue;
      let lat = a.lat[i], lon = a.lon[i];
      if (ok(a.track[i]) && ok(a.kt[i]) && a.flags[i] & 1) {
        const nm = a.kt[i] * (t - a.t[i]) / 3600, angle = a.track[i] * Math.PI / 180;
        lat += nm * Math.cos(angle) / 60; lon += nm * Math.sin(angle) / 60 / Math.cos(lat * Math.PI / 180);
      }
      const nm = us ? milesApart(us.lat, us.lon, lat, lon) : NaN, relativeFt = a.alt[i] - our;
      out.push({ a, lat, lon, nm, relativeFt, alt: a.alt[i], rate: a.rate[i], kt: a.kt[i], track: a.track[i], near: nm < 5 && Math.abs(relativeFt) < 1200, alerted: Boolean(a.flags[i] & 128),
        bearing: us ? (Math.atan2(wrap180(lon - us.lon) * Math.cos(us.lat * Math.PI / 180), lat - us.lat) * 180 / Math.PI + 360) % 360 : NaN });
    }
    return out;
  };
  let distance = 0;
  if (gps) {
    const c = gps.cols;
    let last = null;
    for (let i = 0; i < gps.count; i++) {
      if (c.Status[i] >= 3 && c.HAcc[i] < 50) {
        if (last !== null && c.t[i] - last > 0 && c.t[i] - last < 2) distance += c.Spd[i] * (c.t[i] - last);
        last = c.t[i];
      } else last = null;
    }
  }

  // The session's text, in the log's order.
  const lines = [];
  const levels = names.levels || {};
  const levelName = (n) => String(levels[n] || ["", "advisory", "caution", "warning"][n] || "").toLowerCase();
  if (T.BOOT) {
    const c = T.BOOT.cols;
    for (let i = 0; i < T.BOOT.count; i++) {
      const reason = (names.resets || {})[c.Reason[i]] || `reset ${c.Reason[i]}`;
      const firmware = c.Ver && c.Ver[i] ? `firmware ${c.Ver[i]}+${c.Git[i]}` : `built ${c.Build[i]}`;
      let say = `Started: ${reason}, start ${c.Boots[i]}, ${firmware}`;
      if (c.Prev[i]) say += `. Session ${c.Prev[i]} before it ran ${c.PrevUp[i]} s and ended: ${(names.ends || {})[c.PrevEnd[i]] || c.PrevEnd[i]}`;
      lines.push({ t: c.t[i], kind: "boot", say });
    }
  }
  if (T.CRSH) {
    const c = T.CRSH.cols, hex = (n) => "0x" + (n >>> 0).toString(16).padStart(8, "0");
    for (let i = 0; i < T.CRSH.count; i++) {
      lines.push({ t: c.t[i], kind: "crash", say: `Crash in task ${c.Task[i]} at pc=${hex(c.PC[i])} ra=${hex(c.RA[i])}` });
    }
  }
  if (T.MSG) for (let i = 0; i < T.MSG.count; i++) lines.push({ t: T.MSG.cols.t[i], kind: "note", say: T.MSG.cols.Message[i].trim() });
  if (T.EV) {
    const c = T.EV.cols;
    for (let i = 0; i < T.EV.count; i++) {
      if (c.Id[i] === (names.pressed ?? 22)) {
        const action = (c.Value[i] >> 16) & 0xffff, arg = c.Value[i] & 0xffff;
        lines.push({ t: c.t[i], kind: "press", say: `${(names.actions || {})[action] ?? `action ${action}`}${arg ? ` ${arg}` : ""}` });
      } else {
        const name = (names.events || {})[c.Id[i]] || `event ${c.Id[i]}`, v = c.Value[i];
        // What the event's number means, where the firmware's names say.
        const what = name === "altitude source" ? (names.altitudeSources || {})[v] ?? v
          : name === "GPS fix" ? ({ 2: "2D", 3: "3D" }[v] ?? v)
          : /^(card ready|deleted for room|downloaded)$/.test(name) ? `session ${v}`
          : name === "pod restarted" ? `it had been up ${v} s`
          : name === "started" || !v ? "" : v;
        lines.push({ t: c.t[i], kind: "event", say: name.charAt(0).toUpperCase() + name.slice(1) + (what !== "" ? `: ${what}` : "") });
      }
    }
  }
  // Alerts: each record is the banner as it changed; an empty text is the banner cleared.
  const alerts = [];
  if (T.ALRT) {
    const c = T.ALRT.cols;
    for (let i = 0; i < T.ALRT.count; i++) {
      const open = alerts[alerts.length - 1];
      if (open && open.t1 === null) open.t1 = c.t[i];
      if (c.Text[i]) {
        alerts.push({ t0: c.t[i], t1: null, value: c.Text[i], level: levelName(c.Level[i]) });
        lines.push({ t: c.t[i], kind: "alert", level: levelName(c.Level[i]), say: c.Text[i] });
      }
    }
    if (alerts.length && alerts[alerts.length - 1].t1 === null) alerts[alerts.length - 1].t1 = t1;
  }
  lines.sort((a, b) => a.t - b.t);

  // States through the session, each a row of the first lane.
  const states = [];
  if (alerts.length || T.ALRT) states.push({ id: "alerts", name: "Alert", runs: alerts, kind: "alert" });
  if (T.PANL && T.PANL.count) {
    const c = T.PANL.cols, pages = names.pages || {}, tabs = names.tabs || {};
    const label = Array.from({ length: T.PANL.count }, (_, i) => {
      const page = String(pages[c.Page[i]] ?? `page ${c.Page[i]}`).replace(/Page$/, "");
      const name = page === "Instrument" ? "Flight display" : page;
      return name === "Settings" ? `Settings · ${String(tabs[c.Tab[i]] ?? c.Tab[i]).replace(/Tab$/, "")}` : name;
    });
    states.push({ id: "page", name: "Page", runs: runs(c.t, label, t1), kind: "label" });
  }
  if (T.EV) {
    const presses = lines.filter((l) => l.kind === "press");
    if (presses.length) states.push({ id: "press", name: "Pressed", ticks: presses, kind: "ticks" });
  }
  // A panel with no pod says of every moment that it is lost: left out, with the pod's lanes, unless it was linked once.
  const podSeen = Boolean(T.POD && T.POD.count && T.POD.cols.Conn.some((v) => v));
  if (podSeen) {
    const c = T.POD.cols;
    states.push({ id: "pod", name: "Pod", kind: "onoff", runs: runs(c.t, Array.from(c.Conn, (v) => (v ? "Linked" : "Lost")), t1, 5), on: "Linked" });
  }
  if (gps && gps.count) {
    const c = gps.cols;
    const say = Array.from(c.Status, (s, i) => (s >= 3 ? (c.Fix && (c.Fix[i] >> 8) & 2 ? "3D fix, corrected" : "3D fix") : s === 2 ? "2D fix" : "No fix"));
    states.push({ id: "gps", name: "GPS", kind: "onoff", runs: runs(c.t, say, t1, 5), on: /^3D/ });
  }
  if (T.BAT && T.BAT.count) {
    const c = T.BAT.cols, says = names.battery || {};
    states.push({ id: "bat", in: "power", name: "Battery", kind: "label", runs: runs(c.t, Array.from(c.St, (s) => String(says[s] ?? s)), t1, 60) });
  }
  if (T.HLTH && T.HLTH.count && T.HLTH.cols.Jam) {
    const c = T.HLTH.cols, says = { 0: "Not said", 1: "Clear", 2: "Jamming indicated", 3: "Jammed" };
    states.push({ id: "jam", in: "gps", name: "Jamming", kind: "onoff", on: /^(Clear|Not said)$/, runs: runs(c.t, Array.from(c.Jam, (s) => says[s] ?? String(s)), t1, 10) });
  }
  if (T.HDG && T.HDG.count) {
    const c = T.HDG.cols, verdicts = names.verdicts || {};
    const src = { 1: "REL", 2: "EST", 3: "Compass", 4: "GPS", 5: "Compass and GPS" };
    const say = Array.from(c.Src, (s, i) => `${src[s] ?? s} · ${verdicts[c.Ver[i]] ?? c.Ver[i]}`);
    states.push({ id: "hdg", in: "heading", name: "Heading from", kind: "label", runs: runs(c.t, say, t1, 5) });
  }
  if (T.AIR && T.AIR.count) {
    const c = T.AIR.cols, sources = names.altitudeSources || {};
    states.push({ id: "asrc", in: "altitude", name: "Altitude from", kind: "label",
      runs: runs(c.t, Array.from(c.ASrc, (s) => String(sources[s] ?? s)), t1, 5) });
  }

  const derived = derive(log);
  const resolve = ([type, field, name, none]) => {
    let data = type === "@" ? derived[field] : column(log, type, field);
    if (data && none) data = mapped(data, (v) => (v >= none ? NaN : v));
    return hasData(data) ? { key: `${type}.${field}`, name, t: data.t, v: data.v } : null;
  };
  const lanes = LANES.filter((lane) => podSeen || lane.in !== "pod").map((lane) => ({ ...lane, series: lane.series.map(resolve).filter(Boolean) })).filter((lane) => lane.series.length);

  const boot = T.BOOT && T.BOOT.count ? T.BOOT.cols : null;
  return {
    log, t0, t1, utc0, track, distanceNm: distance / 1852, lines, alerts, states, lanes, derived, traffic, usAt, trafficAt,
    figures: figures({ T, t0, t1, track, distanceNm: distance / 1852, alerts, states, names, traffic, derived }),
    session: boot ? boot.Sess[0] : 0,
    firmware: boot ? (boot.Ver && boot.Ver[0] ? `${boot.Ver[0]}+${boot.Git[0]}` : `built ${boot.Build[0]}`) : "",
    /** Any numeric field as a series, for a lane added from Records. */
    field(type, field) {
      const data = column(log, type, field);
      const meta = T[type] && T[type].fields.find((f) => f.name === field);
      return data ? { key: `${type}.${field}`, name: `${type} ${field}`, unit: meta ? unitText(meta.unit) : "", t: data.t, v: data.v } : null;
    },
  };
}

/** How long something ran, as a reader would say it. */
export function lasted(seconds) {
  if (seconds == null || !ok(seconds)) return "";
  if (seconds < 90) return `${Math.round(seconds)} s`;
  const m = Math.round(seconds / 60);
  return m < 90 ? `${m} min` : `${Math.floor(m / 60)} h ${String(m % 60).padStart(2, "0")}`;
}

const minSec = (s) => `${Math.floor(s / 60)}:${String(Math.floor(s % 60)).padStart(2, "0")}`;
const median = (values) => { const v = Array.from(values).filter(ok).sort((a, b) => a - b); return v.length ? v[v.length >> 1] : NaN; };

/** The session in a line of figures. Each may carry the times it speaks of (`at`), and a tone when it is not well. */
function figures({ T, t0, t1, track, distanceNm, alerts, states, names, traffic, derived }) {
  const out = [];
  if (distanceNm >= 0.1) {
    out.push({ id: "went", name: "Went", value: `${distanceNm.toFixed(1)} NM` });
    let top = 0, at = 0;
    for (let i = 0; i < track.spd.length; i++) if (track.spd[i] > top) { top = track.spd[i]; at = track.t[i]; }
    out.push({ id: "top", name: "Top speed", value: `${Math.round(top)} kt`, at: [at] });
  }
  if (T.AIR && T.AIR.count) {
    let top = -Infinity, at = 0, flew = false;
    const c = T.AIR.cols;
    for (let i = 0; i < T.AIR.count; i++) { if (ok(c.Alt[i]) && c.Alt[i] > top) { top = c.Alt[i]; at = c.t[i]; } if (c.AGL && c.AGL[i] > 200 && c.GS[i] > 40) flew = true; }
    if (flew && ok(top)) out.push({ id: "alt", name: "Highest", value: `${Math.round(top).toLocaleString()} ft`, at: [at] });
  }
  if (T.ALRT) {
    const count = { warning: 0, caution: 0, advisory: 0 };
    for (const a of alerts) count[a.level] = (count[a.level] || 0) + 1;
    const word = { warning: ["warning", "warnings"], caution: ["caution", "cautions"], advisory: ["advisory", "advisories"] };
    const say = Object.keys(word).filter((k) => count[k]).map((k) => `${count[k]} ${word[k][count[k] > 1 ? 1 : 0]}`);
    out.push({ id: "alerts", name: "Alerts", value: say.join(", ") || "None", tone: count.warning ? "warning" : count.caution ? "caution" : "",
      at: alerts.map((a) => a.t0), title: [...new Set(alerts.map((a) => a.value))].join("\n") });
  }
  const others = traffic.filter((a) => !a.ours), nearest = others.find((a) => a.closest);
  if (others.length || (T.TRFS && T.TRFS.count)) out.push({ id: "traffic", name: "Aircraft", value: !others.length ? "None heard" : `${others.length}${nearest ? `, nearest ${nearest.closest.nm.toFixed(1)} NM` : ""}`,
    at: nearest ? [nearest.closest.t] : [], title: nearest ? `${nearest.call || nearest.hex} came closest` : "" });
  const volts = derived.batteryVolt;
  if (volts) {
    const seen = Array.from(volts.v).filter(ok), least = Math.min(...seen);
    if (seen.length) out.push({ id: "battery", name: "Battery", value: seen.length > 1 ? `${seen[0].toFixed(2)} to ${seen[seen.length - 1].toFixed(2)} V` : `${seen[0].toFixed(2)} V`, tone: least < 3.65 ? "caution" : "",
      at: [volts.t[volts.v.indexOf(least)]], title: `Least ${least.toFixed(2)} V` });
  }
  const pod = states.find((s) => s.id === "pod");
  if (pod && T.POD.count) {
    // By time, not by records: the pod's are written at the rate its samples come.
    const linked = pod.runs.reduce((s, r) => s + (r.value === "Linked" ? r.t1 - r.t0 : 0), 0);
    const first = pod.runs.findIndex((r) => r.value === "Linked");
    const lost = first < 0 ? [] : pod.runs.slice(first).filter((r) => r.value === "Lost" && r.t1 - r.t0 > 2);
    const share = linked / Math.max(1e-9, pod.runs.reduce((s, r) => s + r.t1 - r.t0, 0)) * 100;
    out.push({ id: "pod", name: "Pod", value: first < 0 ? "Never linked" : lost.length ? `Lost ${lost.length} time${lost.length > 1 ? "s" : ""}` : `Linked ${share >= 99.95 ? "100" : share.toFixed(1)} %`,
      tone: first < 0 || lost.length ? "caution" : "", at: lost.map((r) => r.t0),
      title: first < 0 ? "" : `Linked ${share.toFixed(1)} % of the session, first ${minSec(pod.runs[first].t0 - t0)} in` });
  }
  if (T.GPS && T.GPS.count) {
    const c = T.GPS.cols;
    let first = -1, fixed = 0;
    for (let i = 0; i < T.GPS.count; i++) if (c.Status[i] >= 3) { fixed++; if (first < 0) first = i; }
    out.push({ id: "gps", name: "GPS", value: first < 0 ? "No fix" : `Fix ${minSec(c.t[first] - t0)} in`, tone: first < 0 ? "caution" : "",
      at: first < 0 ? [] : [c.t[first]], title: first < 0 ? "" : `A 3D fix for ${(fixed / T.GPS.count * 100).toFixed(1)} % of the session, ${median(c.NSats)} satellites at the median` });
  }
  const jam = states.find((s) => s.id === "jam");
  if (jam) {
    const bad = jam.runs.filter((r) => /^Jam/.test(r.value)), share = bad.reduce((s, r) => s + r.t1 - r.t0, 0) / Math.max(1, t1 - t0) * 100;
    if (share >= 1) out.push({ id: "jam", name: "GPS interference", value: `${Math.round(share)} % of the time`, tone: "caution", at: bad.map((r) => r.t0), title: "The receiver's own word. Something noisy near its antenna reads the same as jamming" });
  }
  if (T.PERF && T.PERF.count > 3) {
    const fps = median(T.PERF.cols.FPS);
    let worst = 0, at = 0;
    for (let i = 0; i < T.PERF.count; i++) if (T.PERF.cols.Worst[i] > worst && T.PERF.cols.t[i] - t0 > 15) { worst = T.PERF.cols.Worst[i]; at = T.PERF.cols.t[i]; }
    if (ok(fps)) out.push({ id: "display", name: "Display", value: `${fps.toFixed(0)} Hz`, at: [at], title: `The median; the slowest frame took ${Math.round(worst)} ms` });
  }
  if (T.BOOT && T.BOOT.count) {
    const c = T.BOOT.cols, reason = (names.resets || {})[c.Reason[0]] || `reset ${c.Reason[0]}`;
    out.push({ id: "started", name: "Started by", value: reason, tone: /watchdog|crash|brownout|lockup|glitch/i.test(reason) ? "warning" : "" });
  }
  return out;
}

/** The log's unit names, as a reader would write them. */
export function unitText(unit) {
  return { degheading: "°", deglatitude: "°", deglongitude: "°", deg: "°", "deg/s": "°/s", degC: "°C", "m/s/s": "m/s²",
    satellites: "", "ft/min": "ft/min", nmi: "NM" }[unit] ?? unit ?? "";
}

/** A number for a readout: as many decimals as its size wants. */
export function show(v, unit = "") {
  if (!ok(v)) return "–";
  const a = Math.abs(v);
  const text = a >= 1000 ? v.toFixed(0) : a >= 100 ? v.toFixed(0) : a >= 10 ? v.toFixed(1) : v.toFixed(2);
  return unit ? `${text} ${unit}` : text;
}

export function clock(session, t, seconds = true) {
  if (session.utc0 === null) {
    const s = Math.max(0, t - session.t0), m = Math.floor(s / 60);
    return `${m}:${String(Math.floor(s % 60)).padStart(2, "0")}`;
  }
  const d = new Date((session.utc0 + t) * 1000);
  const two = (n) => String(n).padStart(2, "0");
  return `${two(d.getHours())}:${two(d.getMinutes())}` + (seconds ? `:${two(d.getSeconds())}` : "");
}
