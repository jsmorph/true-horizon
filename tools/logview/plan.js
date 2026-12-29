// The map without the web: seen from straight above, north up, on a grid of our own. Our track, the aircraft the
// receiver heard with where each had been, the rings round us, and the aerodromes from the firmware's own list.
// Nothing here asks anything of the internet.

import { before, valueAt, trackScale, relativeText } from "./model.js";

const INK = "#eef3f8", DIM = "#98a9bb", FAINT = "#62758a", RULE = "#16202b", RULE2 = "#243243", ICE = "#9be3ff", AMBER = "#ffb224", DANGER = "#ff5a5a";
const CHOSEN = "#e76624", NIGHT = "#03060a";
const RINGS = [0.1, 0.2, 0.5, 1, 2, 5, 10, 20, 50, 100, 200];
const FONT = '"Barlow", "Segoe UI", sans-serif';
const rad = Math.PI / 180;
const ok = (x) => x === x && x !== Infinity && x !== -Infinity;

export class PlanMap {
  constructor(el, hooks) {
    this.el = el; this.hooks = hooks;
    this.canvas = document.createElement("canvas");
    this.canvas.className = "plan";
    el.append(this.canvas);
    this.session = null; this.series = null; this.chosen = null; this.following = false; this.pending = false;
    this.lat = 0; this.lon = 0; this.scale = 40;  // The centre, and pixels to the nautical mile.
    this.places = [];
    this.ready = Promise.resolve();
    this.input();
  }

  setSatellite() {}
  setPlaces(places) { this.places = places; this.request(); }
  async show(session) {
    this.session = session; this.series = null; this.colours = null; this.chosen = null; this.at = session.t0;
    this.paths();
    this.fit();
  }
  colourBy(series, lane) {
    this.series = series; this.lane = lane;
    this.colours = series && this.session ? trackScale(this.session.track, series, lane) : null;
    const s = this.colours;
    this.hooks.onLegend?.(s && { name: `${lane?.title ?? ""}${lane && lane.series.length > 1 ? ` · ${series.name}` : ""}`, unit: lane?.unit ?? series.unit ?? "", lo: s.lo, hi: s.hi, ramp: s.ramp });
    this.request();
  }
  choose(aircraft) { this.chosen = aircraft; this.request(); }

  /** Our track thinned to what a screen can show, once a log. */
  paths() {
    const k = this.session.track, n = k.t.length, step = Math.max(1, Math.floor(n / 6000));
    this.own = [];
    for (let i = 0; i < n; i += step) this.own.push(i);
    if (n && this.own[this.own.length - 1] !== n - 1) this.own.push(n - 1);
  }

  x(lon) { return this.w / 2 + (lon - this.lon) * 60 * Math.cos(this.lat * rad) * this.scale; }
  y(lat) { return this.h / 2 - (lat - this.lat) * 60 * this.scale; }

  /** All of our track. One that went nowhere, as on a bench or a hill, is shown with 10 NM round it, or 2 with no traffic. */
  fit() {
    const s = this.session;
    if (!s || !this.w) { this.wantFit = true; return; }
    this.wantFit = false;
    const k = s.track;
    let points = Array.from(k.t, (_, i) => [k.lat[i], k.lon[i]]), least = s.traffic.length ? 10 : 2;
    if (!points.length) { for (const a of s.traffic) for (let i = 0; i < a.t.length; i++) if (ok(a.lat[i])) points.push([a.lat[i], a.lon[i]]); }
    if (!points.length) return this.request();
    let n = -Infinity, so = Infinity, e = -Infinity, w = Infinity;
    for (const [la, lo] of points) { n = Math.max(n, la); so = Math.min(so, la); e = Math.max(e, lo); w = Math.min(w, lo); }
    this.lat = (n + so) / 2; this.lon = (e + w) / 2;
    const high = (n - so) * 60, wide = (e - w) * 60 * Math.cos(this.lat * rad), side = Math.min(this.w, this.h);
    this.scale = high < 1 && wide < 1 ? side / (2.2 * least) : Math.min((this.w - 90) / Math.max(wide, 0.01), (this.h - 90) / Math.max(high, 0.01));
    this.request();
  }
  zoom(by, x = this.w / 2, y = this.h / 2) {
    const lon = this.lon + (x - this.w / 2) / (60 * Math.cos(this.lat * rad) * this.scale), lat = this.lat - (y - this.h / 2) / (60 * this.scale);
    this.scale = Math.min(20000, Math.max(0.5, this.scale * by));
    this.lon = lon - (x - this.w / 2) / (60 * Math.cos(this.lat * rad) * this.scale);
    this.lat = lat + (y - this.h / 2) / (60 * this.scale);
    this.request();
  }

  input() {
    const c = this.canvas;
    let drag = null;
    const local = (e) => { const r = c.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
    c.addEventListener("pointerdown", (e) => { if (e.button) return; const [x, y] = local(e); c.setPointerCapture(e.pointerId); drag = { x, y, lat: this.lat, lon: this.lon, moved: false }; });
    c.addEventListener("pointermove", (e) => {
      const [x, y] = local(e);
      if (drag) {
        if (Math.hypot(x - drag.x, y - drag.y) > 4) drag.moved = true;
        if (drag.moved) {
          this.lat = drag.lat + (y - drag.y) / (60 * this.scale);
          this.lon = drag.lon - (x - drag.x) / (60 * Math.cos(this.lat * rad) * this.scale);
          this.request();
        }
        return;
      }
      const t = this.trackAt(x, y);
      c.style.cursor = t !== null || this.craftAt(x, y) ? "pointer" : "grab";
      if (t !== null || this.peeking) this.hooks.onPeek?.(t);
      this.peeking = t !== null;
    });
    c.addEventListener("pointerup", (e) => {
      if (drag && !drag.moved) {
        const [x, y] = local(e), craft = this.craftAt(x, y), t = craft ? null : this.trackAt(x, y);
        if (craft) this.hooks.onAircraft?.(craft === this.chosen ? null : craft);
        else if (t !== null) this.hooks.onCursor?.(t);
        else if (this.chosen) this.hooks.onAircraft?.(null);
      }
      drag = null;
    });
    c.addEventListener("pointercancel", () => { drag = null; });
    c.addEventListener("pointerleave", () => { if (this.peeking) { this.peeking = false; this.hooks.onPeek?.(null); } });
    c.addEventListener("dblclick", (e) => this.zoom(2, ...local(e)));
    c.addEventListener("wheel", (e) => { e.preventDefault(); this.zoom(Math.exp(-e.deltaY * 0.0016), ...local(e)); }, { passive: false });
  }
  craftAt(x, y) {
    let best = null, reach = 16;
    for (const m of this.marks || []) { const d = Math.hypot(m.x - x, m.y - y); if (d < reach) { reach = d; best = m.a; } }
    return best;
  }
  /** The time of the fix under the pointer, the one nearest in time to the cursor where we passed twice. */
  trackAt(x, y) {
    const k = this.session?.track;
    if (!k || !k.t.length || this.still) return null;
    const now = this.hooks.cursor?.() ?? 0;
    let best = null, away = Infinity;
    for (const i of this.own) {
      if (Math.hypot(this.x(k.lon[i]) - x, this.y(k.lat[i]) - y) > 9) continue;
      const d = Math.abs(k.t[i] - now);
      if (d < away) { away = d; best = k.t[i]; }
    }
    return best;
  }

  setCursor(t, { follow = false } = {}) {
    this.at = t;
    if (follow && this.following && this.session) {
      const us = this.session.usAt(t);
      if (us) {
        const x = this.x(us.lon), y = this.y(us.lat);
        if (x < this.w * 0.25 || x > this.w * 0.75 || y < this.h * 0.25 || y > this.h * 0.75) { this.lat = us.lat; this.lon = us.lon; }
      }
    }
    this.request();
  }
  resize() {
    const w = this.el.clientWidth, h = this.el.clientHeight, dpr = window.devicePixelRatio || 1;
    if (!w || !h) return;
    if (w !== this.w || h !== this.h || dpr !== this.dpr) {
      this.w = w; this.h = h; this.dpr = dpr;
      this.canvas.width = Math.round(w * dpr); this.canvas.height = Math.round(h * dpr);
      this.canvas.style.width = `${w}px`; this.canvas.style.height = `${h}px`;
    }
    if (this.wantFit) this.fit(); else this.draw();
  }
  request() {
    if (this.pending) return;
    this.pending = true;
    requestAnimationFrame(() => { this.pending = false; this.draw(); });
  }

  draw() {
    const s = this.session;
    if (!s || !this.w) return;
    const c = this.canvas.getContext("2d");
    c.setTransform(this.dpr, 0, 0, this.dpr, 0, 0);
    c.fillStyle = "#050a10"; c.fillRect(0, 0, this.w, this.h);
    c.lineJoin = "round"; c.lineCap = "round"; c.textBaseline = "middle";
    this.boxes = [];
    const us = s.usAt(this.at);
    this.drawPlaces(c);
    this.drawRings(c, us);
    this.drawTrails(c);
    this.drawOwn(c);
    this.drawAlerts(c);
    this.drawTraffic(c, us);
    if (us) this.arrow(c, this.x(us.lon), this.y(us.lat), us.nose, 11, ICE, true);
    this.drawScale(c);
    if (!us && !s.traffic.length) { c.font = `500 13px ${FONT}`; c.fillStyle = DIM; c.textAlign = "center"; c.fillText("No position in this log", this.w / 2, this.h / 2); c.textAlign = "left"; }
  }
  inside(x, y, m = 40) { return x > -m && y > -m && x < this.w + m && y < this.h + m; }
  /** A label's room, taken if it is free. */
  room(x, y, w, h) {
    if (this.boxes.some((b) => x < b[0] + b[2] && x + w > b[0] && y < b[1] + b[3] && y + h > b[1])) return false;
    this.boxes.push([x, y, w, h]);
    return true;
  }

  drawPlaces(c) {
    // The larger first, and the small ones only close in.
    const least = this.scale < 4 ? 2 : this.scale < 12 ? 1 : 0;
    const seen = [];
    for (const p of this.places) {
      if (p[3] < least) continue;
      const x = this.x(p[2]), y = this.y(p[1]);
      if (this.inside(x, y, 10)) seen.push([p, x, y]);
    }
    seen.sort((a, b) => b[0][3] - a[0][3]);
    c.font = `500 11px ${FONT}`;
    for (const [p, x, y] of seen.slice(0, 150)) {
      c.strokeStyle = "#3d5873"; c.lineWidth = 1.2;
      c.beginPath(); c.arc(x, y, 3.5, 0, 7); c.stroke();
      if (!this.room(x - 5, y - 8, c.measureText(p[0]).width + 16, 16)) continue;
      c.fillStyle = "#5f7d9b"; c.fillText(p[0], x + 8, y + 0.5);
    }
  }
  drawRings(c, us) {
    if (!us) return;
    const x = this.x(us.lon), y = this.y(us.lat), side = Math.min(this.w, this.h);
    c.font = `500 11px ${FONT}`; c.lineWidth = 1;
    const first = RINGS.findIndex((r) => r * this.scale > side * 0.14);
    for (const r of RINGS.slice(Math.max(0, first), Math.max(0, first) + 3)) {
      const px = r * this.scale;
      c.strokeStyle = RULE2; c.setLineDash([3, 5]);
      c.beginPath(); c.arc(x, y, px, 0, 2 * Math.PI); c.stroke();
      c.setLineDash([]);
      c.fillStyle = FAINT; c.textAlign = "center"; c.fillText(`${r} NM`, x, y - px - 8); c.textAlign = "left";
    }
  }
  drawOwn(c) {
    const k = this.session.track;
    // Where all of it fits under the craft's own mark there is no line to draw or point at, only the receiver's wander.
    let far = 0;
    for (const i of this.own) far = Math.max(far, Math.abs(k.lat[i] - k.lat[0]), Math.abs(k.lon[i] - k.lon[0]) * Math.cos(this.lat * rad));
    this.still = far * 60 * this.scale < 8;
    if (this.still) return;
    for (const pass of [0, 1]) {
      let last = -1, colour = null;
      c.lineWidth = pass ? 2.4 : 5;
      for (const i of this.own) {
        const x = this.x(k.lon[i]), y = this.y(k.lat[i]);
        const bin = pass && this.colours ? this.colours.bin(this.colours.values[i]) : -1;
        const want = !pass ? NIGHT : !this.colours ? ICE : bin < 0 ? FAINT : this.colours.ramp[bin];
        const gap = last >= 0 && k.t[i] - k.t[last] > 5 + (i - last);
        if (last < 0 || gap || want !== colour) {
          if (last >= 0) c.stroke();
          c.strokeStyle = colour = want;
          c.beginPath();
          if (last >= 0 && !gap) c.moveTo(this.x(k.lon[last]), this.y(k.lat[last])); else c.moveTo(x, y);
        }
        c.lineTo(x, y);
        last = i;
      }
      if (last >= 0) c.stroke();
    }
  }
  drawTrails(c) {
    for (const a of this.session.traffic) {
      const chosen = a === this.chosen;
      if (this.chosen && !chosen) c.globalAlpha = 0.35;
      // Where it has been up to now, brightest over the last three minutes; a chosen one's whole way.
      const last = chosen ? a.t.length - 1 : before(a.t, this.at);
      for (const recent of chosen ? [false] : [false, true]) {
        c.strokeStyle = chosen ? CHOSEN : recent ? DIM : "#2b3a4a"; c.lineWidth = chosen ? 2.2 : recent ? 1.6 : 1.1;
        c.beginPath();
        let pen = false, was = 0;
        for (let i = 0; i <= last; i++) {
          if (!ok(a.lat[i]) || (recent && this.at - a.t[i] > 180)) { pen = false; continue; }
          const x = this.x(a.lon[i]), y = this.y(a.lat[i]);
          if (pen && a.t[i] - was < 45) c.lineTo(x, y); else c.moveTo(x, y);
          pen = true; was = a.t[i];
        }
        c.stroke();
      }
      c.globalAlpha = 1;
    }
  }
  drawAlerts(c) {
    if (this.still) return;
    for (const a of this.session.alerts) {
      const us = this.session.usAt(a.t0);
      if (!us) continue;
      const x = this.x(us.lon), y = this.y(us.lat);
      if (!this.inside(x, y)) continue;
      c.fillStyle = a.level === "warning" ? DANGER : a.level === "caution" ? AMBER : INK; c.strokeStyle = NIGHT; c.lineWidth = 1.5;
      c.beginPath(); c.moveTo(x, y - 6); c.lineTo(x + 6, y); c.lineTo(x, y + 6); c.lineTo(x - 6, y); c.closePath(); c.fill(); c.stroke();
    }
  }
  arrow(c, x, y, heading, size, colour, filled) {
    c.save();
    c.translate(x, y);
    c.beginPath();
    if (ok(heading)) { c.rotate(heading * rad); c.moveTo(0, -size); c.lineTo(size * 0.76, size * 0.8); c.lineTo(0, size * 0.4); c.lineTo(-size * 0.76, size * 0.8); }
    else { c.moveTo(0, -size * 0.8); c.lineTo(size * 0.65, 0); c.lineTo(0, size * 0.8); c.lineTo(-size * 0.65, 0); }
    c.closePath();
    c.strokeStyle = NIGHT; c.lineWidth = 4; c.stroke();
    if (filled) { c.fillStyle = colour; c.fill(); } else { c.fillStyle = NIGHT; c.fill(); c.strokeStyle = colour; c.lineWidth = 1.6; c.stroke(); }
    c.restore();
  }
  drawTraffic(c, us) {
    this.marks = [];
    const now = this.session.trafficAt(this.at);
    if (us) this.room(this.x(us.lon) - 11, this.y(us.lat) - 11, 22, 22);
    now.sort((p, q) => (q.a === this.chosen) - (p.a === this.chosen) || (p.nm || 0) - (q.nm || 0));
    for (const p of now) {
      const x = this.x(p.lon), y = this.y(p.lat);
      if (!this.inside(x, y, 0)) continue;
      const colour = p.alerted ? AMBER : p.a === this.chosen ? CHOSEN : INK;
      this.marks.push({ x, y, a: p.a });
      this.arrow(c, x, y, p.track, 8.5, colour, p.near || p.alerted);
      const name = p.a.call || p.a.hex, more = [relativeText(p), p.kt ? `${Math.round(p.kt)} kt` : ""].filter(Boolean).join("  ");
      c.font = `600 11.5px ${FONT}`;
      const w = Math.max(c.measureText(name).width, c.measureText(more).width) + 4;
      for (const side of [1, -1]) {
        const left = side > 0 ? x + 12 : x - 12 - w;
        if (!this.room(left, y - 14, w, 28)) continue;
        for (const [line, dy, ink] of [[name, -7, p.a === this.chosen ? INK : DIM], [more, 7, colour]]) {
          c.strokeStyle = NIGHT; c.lineWidth = 3; c.strokeText(line, left + 1, y + dy); c.fillStyle = ink; c.fillText(line, left + 1, y + dy);
        }
        break;
      }
    }
  }
  drawScale(c) {
    const nm = [...RINGS].reverse().find((r) => r * this.scale < 130) ?? 0.1, px = nm * this.scale, x = this.w - px - 16, y = this.h - 14;
    c.strokeStyle = DIM; c.lineWidth = 1;
    c.beginPath(); c.moveTo(x, y - 4); c.lineTo(x, y); c.lineTo(x + px, y); c.lineTo(x + px, y - 4); c.stroke();
    c.font = `500 11px ${FONT}`; c.fillStyle = DIM; c.textAlign = "center"; c.fillText(`${nm} NM`, x + px / 2, y - 10); c.textAlign = "left";
  }
}

// What the panel showed at the time looked at, small: the horizon, the speed, the altitude and the heading.
export class Instrument {
  constructor(canvas) { this.canvas = canvas; }
  show(session) {
    const col = (type, field) => { const r = session.log.types[type]; return r?.count && r.cols[field] ? { t: r.cols.t, v: r.cols[field] } : null; };
    this.of = { roll: col("ATT", "Roll"), pitch: col("ATT", "Pitch"), yaw: col("ATT", "Yaw"), ias: col("AIR", "IAS"), gs: col("AIR", "GS"), alt: col("AIR", "Alt"), vs: col("AIR", "VS") };
    this.canvas.hidden = !this.of.roll && !this.of.alt;
  }
  setCursor(t) {
    if (!this.of || this.canvas.hidden) return;
    const v = Object.fromEntries(Object.entries(this.of).map(([k, s]) => [k, s ? valueAt(s, t, 1.5) : NaN]));
    const W = 216, H = 132, dpr = window.devicePixelRatio || 1, c = this.canvas.getContext("2d");
    if (this.canvas.width !== Math.round(W * dpr)) { this.canvas.width = Math.round(W * dpr); this.canvas.height = Math.round(H * dpr); }
    c.setTransform(dpr, 0, 0, dpr, 0, 0);
    c.clearRect(0, 0, W, H);
    c.save(); c.beginPath(); c.rect(0, 0, W, H); c.clip();
    const cx = W / 2, cy = H / 2, perDeg = 2.1, lit = ok(v.roll) && ok(v.pitch);
    c.fillStyle = "#0a121b"; c.fillRect(0, 0, W, H);
    if (lit) {
      c.save(); c.translate(cx, cy); c.rotate(-v.roll * rad); c.translate(0, v.pitch * perDeg);
      c.fillStyle = "#153e6b"; c.fillRect(-300, -600, 600, 600); c.fillStyle = "#3a2b1c"; c.fillRect(-300, 0, 600, 600);
      c.fillStyle = "#e3f4ff"; c.fillRect(-300, -0.6, 600, 1.2);
      for (let p = -30; p <= 30; p += 10) if (p) { c.fillStyle = "#ffffffaa"; c.fillRect(-16, -p * perDeg - 0.5, 32, 1); }
      c.restore();
      c.strokeStyle = AMBER; c.lineWidth = 2.5; c.beginPath(); c.moveTo(cx - 32, cy); c.lineTo(cx - 12, cy); c.lineTo(cx - 8, cy + 5); c.moveTo(cx + 32, cy); c.lineTo(cx + 12, cy); c.lineTo(cx + 8, cy + 5); c.stroke();
    }
    c.textBaseline = "middle";
    const box = (x, y, w, h, value, name, align) => {
      c.fillStyle = "#050a10d9"; c.fillRect(x, y, w, h);
      c.textAlign = align; const at = align === "left" ? x + 7 : align === "right" ? x + w - 7 : x + w / 2;
      c.font = `600 15px ${FONT}`; c.fillStyle = INK; c.fillText(value, at, y + (name ? 13 : h / 2 + 0.5));
      if (name) { c.font = `500 10.5px ${FONT}`; c.fillStyle = DIM; c.fillText(name, at, y + 28); }
    };
    const n = (x, f = (y) => String(Math.round(y))) => (ok(x) ? f(x) : "–");
    box(0, cy - 19, 54, 38, n(ok(v.ias) ? v.ias : v.gs), ok(v.ias) ? "kt air" : "kt ground", "left");
    box(W - 62, cy - 19, 62, 38, n(v.alt, (x) => Math.round(x).toLocaleString()), ok(v.vs) ? `${v.vs >= 5 ? "+" : v.vs <= -5 ? "−" : ""}${Math.abs(Math.round(v.vs / 10) * 10)} fpm` : "ft", "right");
    box(cx - 24, 0, 48, 20, n(v.yaw, (x) => `${String(Math.round((x + 360) % 360)).padStart(3, "0")}°`), "", "center");
    if (!lit) { c.textAlign = "center"; c.font = `500 11.5px ${FONT}`; c.fillStyle = DIM; c.fillText("No attitude", cx, cy); }
    c.textAlign = "left";
    c.restore();
  }
}
