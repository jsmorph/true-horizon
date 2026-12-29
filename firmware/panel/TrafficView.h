#pragma once
// Other aircraft on the moving map and on the flight display's outside view, from the ADS-B receiver (Traffic.h).
//
// The symbol is an arrowhead the way it goes, or a diamond when it has not said. Hollow, and filled once it is near:
// within 5 NM and 1,200 ft. Beside it its call sign, then its height against ours in hundreds of feet, + above, with an
// arrow while it climbs or descends faster than 500 ft a minute; without a height of our own to compare, its pressure altitude.
//
// One that comes too close (threatSeconds, Traffic.h) turns amber, and TRAFFIC says where to look. Never which way to
// fly: an aircraft without ADS-B is not there at all, and what is drawn is an aid to looking outside.
// In the simulator, a few that are made up (simTraffic).
constexpr float trafficNearNm = 5, trafficNearFt = 1200;
constexpr float trafficViewNm = 20;                      // On the outside view: farther, there is nothing to see by eye.
constexpr int trafficViewMost = 8, trafficNamed = 5;     // The nearest so many, and those with their words.
// The heights that matter to us now: the band traffic displays call normal. An airliner far above steps back: its symbol
// fainter, on the map its height alone, on the outside view its words only while few others have any.
constexpr float trafficBandFt = 2700;
constexpr int trafficNamedFar = 2;
constexpr uint16_t trafficInk = rgb(0x7DEBFF);  // Cyan: never taken for our own aircraft, which is white.
struct TrafficTarget {
  double latitude, longitude;  // By now.
  float nm, bearing;           // From us, true; NAN with no position of our own.
  float relativeFt;            // Its pressure altitude less ours; NAN when either is not known.
  float track;                 // NAN when it has not said.
  uint32_t icao;
  int altitudeFt, speedKt;
  int8_t trend;  // 1 climbing, -1 descending.
  bool hasAltitude, airborne, near, alerted, parting;
  bool told;   // NEARBY TRAFFIC has had it (NearbyTraffic).
  bool level;  // Within trafficBandFt of our height, or neither known.
  char call[9];
};
struct TrafficOnView {
  float x, y, size;
  int16_t labelX, labelY;  // The first line's left end, on its middle; 0 with none.
  uint8_t target;
};
TrafficTarget trafficTargets[traffic::Table::most];
int trafficTargetCount = 0;
TrafficOnView trafficOnView[trafficViewMost];
int trafficOnViewCount = 0;

// Six aircraft for the simulator, circling where it was when it started or was last moved. All are over 1,200 ft
// above, so none starts with a box of its own or is met on the way down; flown towards, each is told of as a real
// one is. On the cabin unit v2 only, which has the receiver; a check may put its own in the table.
struct SimTraffic {
  enum : uint8_t { Off, Fleet, Given } from = TH_CABIN2 ? Fleet : Off;
  traffic::Table table;
  double latitude = 0, longitude = 0, lastLat = 0, lastLon = 0;
  float altitudeFt = 0, lastFt = 0;
  uint32_t at = 0;
  bool placed = false;
  void step(double lat, double lon, float ourFt, uint32_t now) {
    if (from != Fleet) return;
    // Moved, not flown: a mile or a thousand feet since the last frame. They are put round the new place, at its height.
    const bool moved = placed && (traffic::Table::distanceNm(lat, lon, lastLat, lastLon) > 1 || fabsf(ourFt - lastFt) > 1000);
    lastLat = lat, lastLon = lon, lastFt = ourFt;
    if (!placed || moved || traffic::Table::distanceNm(lat, lon, latitude, longitude) > 25) {
      latitude = lat, longitude = lon, altitudeFt = isfinite(ourFt) ? ourFt : 3000, placed = true;
      table = traffic::Table{};
    } else if (now - at < 1000)
      return;
    at = now;
    static const struct {
      const char* call;
      float north, east, radius, kt, above;  // NM, knots, feet.
      int rate;
    } fleet[] = {{"SIM101", 5, 2, 2, 105, 1500, 0},     {"SIM202", 2, -7, 2.5f, -120, 1900, 0}, {"SIM303", 12, 5, 6, 240, 4200, -900},
                 {"SIM404", -7, 6, 3, 95, 2400, 700}, {"SIM505", -6, -9, 2, 110, 2700, 0},    {"SIM606", 4, 16, 5, -280, 7500, 0}};
    for (unsigned i = 0; i < sizeof(fleet) / sizeof(fleet[0]); i++) {
      const auto& f = fleet[i];
      double angle = f.kt * (now / 3600000.0) / f.radius + i * 1.7, cosine = fmax(.05, cos(latitude * .017453292519943295));
      traffic::Aircraft a;
      a.icao = 1 + i, a.at = now ? now : 1, a.frames = 1;
      a.airborne = a.placed = a.hasAltitude = a.hasTrack = a.hasSpeed = a.hasRate = true;
      strcpy(a.call, f.call);
      a.latitude = latitude + (f.north + f.radius * cos(angle)) / 60;
      a.longitude = longitude + (f.east + f.radius * sin(angle)) / 60 / cosine;
      a.trackDeg = int(fmod(angle * 57.29577951308232 + (f.kt > 0 ? 90 : 270) + 7200, 360));
      a.speedKt = int(fabsf(f.kt));
      a.altitudeFt = int(altitudeFt + f.above + (f.rate ? 600 * sinf(now * .00002f + i) : 0));
      a.rateFpm = f.rate;
      table.keep(a);
    }
  }
};
SimTraffic simTraffic;
inline const traffic::Table& trafficTable(const Shown& s) { return s.sim ? simTraffic.table : trafficHeard; }
// The altimeter's before its setting, which is what the others send. NAN without one.
inline float ourPressureFt(const Shown& s) { return s.alt ? altitudeTape.value : NAN; }
uint32_t trafficShown = 0;  // The one the map was opened for (showTrafficOnMap), ringed there.
uint32_t trafficTouched[trafficViewMost] = {};  // Those on the outside view that take a finger, by their target's `arg`.

inline const char* trafficHeight(const TrafficTarget& t) {
  if (isfinite(t.relativeFt)) {
    int hundreds = int(lroundf(t.relativeFt / 100));
    return !hundreds ? "00" : fmt("%s%02d", hundreds < 0 ? MINUS : "+", abs(hundreds));
  }
  return t.hasAltitude ? fmt("%s ft", thousands(lroundf(t.altitudeFt / 100.f) * 100)) : "";
}
// The arrow after that height, its middle at x: up for a climb.
constexpr int trendRoom = dp(9);
void trendArrow(float x, float y, int way, uint16_t colour) {
  if (!way) return;
  float tip = y - way * dp(5.f), foot = y + way * dp(4.f), barb = tip + way * dp(3.5f);
  for (int pass = 0; pass < 2; pass++) {
    float half = pass ? .6f : 1.8f;
    uint16_t c = pass ? colour : night;
    stroke(x, foot, x, tip, half, c);
    stroke(x, tip, x - dp(3.f), barb, half, c);
    stroke(x, tip, x + dp(3.f), barb, half, c);
  }
}
inline float trafficNose(const Shown& s) {
  float nose = trueHeadingOf(s);
  return isfinite(nose) ? nose : s.trk || s.anyTrack ? s.track : NAN;
}
// The hour of a clock face at an angle from the nose.
inline int trafficClock(float degrees) { return 1 + (int(lroundf(fmodf(degrees + 720, 360) / 30)) + 11) % 12; }
// The aircraft TRAFFIC is up for: the one soonest here, and the one told of kept unless another is 5 s sooner, so the
// call does not go back and forth between two.
void tellTraffic(const Shown& s, const TrafficTarget* soonest, float soonestS, const TrafficTarget* told, float toldS) {
  TrafficAlert& a = trafficAlert;
  const TrafficTarget* t = told && !(soonestS < toldS - 5) ? told : soonest;
  a.on = t != nullptr;
  if (!t) {
    a.icao = 0;
    return;
  }
  if (a.icao != t->icao) a.icao = t->icao, a.calls++;
  a.clock = trafficClock(t->bearing - trafficNose(s));
  a.nm = t->nm;
  a.relativeFt = t->relativeFt;
  a.parting = t->parting;
  // High and low past 200 ft, as the eye would look for it.
  const char* level = !isfinite(a.relativeFt) ? "" : a.relativeFt > 200 ? "+TRAFFIC HIGH" : a.relativeFt < -200 ? "+TRAFFIC LOW" : "+TRAFFIC LEVEL";
  int miles = a.nm < .75f ? 0 : int(lroundf(a.nm));
  int n = snprintf(a.said, sizeof(a.said), "TRAFFIC+CLOCK %d%s", a.clock, level);
  if (miles <= 6) snprintf(a.said + n, sizeof(a.said) - n, "+MILES %d", miles);
}
// NEARBY TRAFFIC: the closest aircraft within trafficNearNm and trafficNearFt that is not a threat, in the box the other
// advisories have, with where to look for it, as it may be behind. Once for each aircraft, for 20 s on screen in all or
// until two taps put it away; over when the aircraft is no longer near, or when TRAFFIC comes for it. In the air, and in a
// car too, where TRAFFIC is quiet: it is not said, and it is how the receiver can be seen to work on the road.
struct NearbyTraffic {
  static constexpr uint32_t sayMs = 20000;
  uint32_t icao = 0;  // The one it is up for; 0 with none.
  uint32_t shownMs = 0, steppedAt = 0;
  int clock = 12;
  float hundreds = NAN, tenths = NAN;  // Its height against ours and its distance as written, each kept steady.
  // Once a frame, after stepTraffic. `onScreen` is the alert that was up since the last one.
  void step(const Shown& s, const char* onScreen, uint32_t now) {
    uint32_t ms = steppedAt ? now - steppedAt : 0;
    steppedAt = now ? now : 1;
    float nose = trafficNose(s);
    bool watch = (airGroundState.state == AirGround::Airborne || (drivingMode && !s.sim)) && s.place && isfinite(nose) &&
                 s.placeSource == PositionSource::Gps && !gps.spoofed();
    if (icao && onScreen && !strcmp(onScreen, "NEARBY TRAFFIC")) {
      shownMs += ms;
      tell(s, icao);
      if (shownMs >= sayMs) icao = 0;
    }
    if (trafficAlert.on) tell(s, trafficAlert.icao);
    const TrafficTarget *up = nullptr, *next = nullptr;
    for (int i = 0; i < trafficTargetCount && watch; i++) {  // The nearest first.
      const TrafficTarget& t = trafficTargets[i];
      if (!t.near || t.alerted) continue;
      if (t.icao == icao) up = &t;
      if (!next && !t.told && !(trafficAlert.on && t.icao == trafficAlert.icao)) next = &t;
    }
    // One not on screen yet, a higher alert being up, gives its place to a nearer.
    if (next && (!up || !shownMs) && next != up) up = next, shownMs = 0, hundreds = tenths = NAN, clock = 0;
    icao = up ? up->icao : 0;
    if (!up) return;
    // The hour moves only when the aircraft is half as far again past its edge.
    float off = fmodf(up->bearing - nose - clock * 30 + 1260, 360) - 180;
    if (!clock || fabsf(off) > 22.5f) clock = trafficClock(up->bearing - nose);
    steadyFigure(hundreds, up->relativeFt, 100);
    steadyValue(tenths, up->nm, .1f);
  }
  // Put away by the pilot: it has been read, and tell() has it already.
  void dismiss() { icao = 0; }

 private:
  static void tell(const Shown& s, uint32_t which) {
    for (traffic::Aircraft& a : (s.sim ? simTraffic.table : trafficHeard).list)
      if (a.at && a.icao == which) a.told = true;
  }
} nearbyTraffic;
const char* nearbyTrafficLine() {
  const NearbyTraffic& n = nearbyTraffic;
  long feet = lroundf(n.hundreds);
  if (!feet) return fmt("%d o'clock " DOT " same height " DOT " %.1f NM", n.clock, n.tenths);
  return fmt("%d o'clock " DOT " %s ft %s " DOT " %.1f NM", n.clock, thousands(labs(feet)), feet < 0 ? "below" : "above", n.tenths);
}
// Once a frame, before the alerts and before either is laid out.
void stepTraffic(const Shown& s, uint32_t now) {
  trafficTargetCount = 0;
  traffic::Table* table = &trafficHeard;
  trafficAlert.on = false;
  // Judged in the air, from our own position and speed by GPS, and not one it says is spoofed.
  bool watch = airGroundState.state == AirGround::Airborne && !drivingMode && s.place && ((s.gs && s.trk) || s.anyTrack) && isfinite(trafficNose(s)) &&
               s.placeSource == PositionSource::Gps && !gps.spoofed();
  float agl = isfinite(s.gpsAglFt) ? s.gpsAglFt : s.heightSource != HeightSource::None ? float(s.heightFt) : NAN;
  const traffic::Limits& limits = (isfinite(agl) ? agl <= traffic::lowAglFt : s.gsKt < traffic::lowKt) ? traffic::lowLimits : traffic::highLimits;
  float soonestS = INFINITY, toldS = INFINITY;
  TrafficTarget soonest, told;
  float ourFt = ourPressureFt(s);
  if (s.sim) {
    if (simTraffic.from == SimTraffic::Off) return;
    if (s.place) simTraffic.step(simLatitudeNow(), simLongitudeNow(), flight.altitude / .3048f, now);
    table = &simTraffic.table;
  }
  for (traffic::Aircraft& a : table->list) {
    if (!table->placed(a, now)) {
      a.alerted = false, a.threatSince = 0;
      continue;
    }
    TrafficTarget t{};
    t.icao = a.icao;
    a.now(now, t.latitude, t.longitude);
    t.nm = t.bearing = NAN;
    if (s.place) {
      t.nm = traffic::Table::distanceNm(s.placeLatitude, s.placeLongitude, t.latitude, t.longitude);
      float north = float(t.latitude - s.placeLatitude), east = float(terrain::wrap(t.longitude - s.placeLongitude) * cos(s.placeLatitude * .017453292519943295));
      t.bearing = atan2f(east, north) * 57.2957795f;
    }
    t.hasAltitude = a.hasAltitude, t.altitudeFt = a.altitudeFt;
    t.relativeFt = a.hasAltitude && isfinite(ourFt) ? a.altitudeFt - ourFt : NAN;
    if (!s.sim) {
      a.apart |= airGroundState.state == AirGround::Airborne && s.placeSource == PositionSource::Gps && t.nm > .3f && now - a.placedAt < 3000;
      if (s.place && s.gs && s.trk && isfinite(t.relativeFt)) ownShip.judge(a, t.nm, t.relativeFt, s.track, s.gsKt, now);
      if (a.icao == ownShip.icao) continue;
    }
    t.track = a.hasTrack ? float(a.trackDeg) : NAN;
    t.speedKt = a.hasSpeed ? a.speedKt : 0;
    a.trend = a.hasRate && abs(a.rateFpm) >= (a.rateFpm * a.trend > 0 ? 350 : 500) ? (a.rateFpm > 0 ? 1 : -1) : 0;
    t.trend = a.trend;
    t.airborne = a.airborne;
    t.level = a.level = !(fabsf(t.relativeFt) > trafficBandFt + (a.level ? 200 : 0));
    t.near = a.near = a.airborne && t.nm < trafficNearNm + (a.near ? .3f : 0) && fabsf(t.relativeFt) < trafficNearFt + (a.near ? 100 : 0);
    // One without a track or a speed is judged by the distance alone, as if it stood still.
    float seconds = NAN;
    if (watch && a.airborne && now - a.placedAt < 10000 && (s.sim || a.icao != ownShip.candidate)) {
      const float rad = .0174532925f;
      float kt = a.hasTrack ? float(t.speedKt) : 0;
      traffic::Encounter e{t.nm * cosf(t.bearing * rad), t.nm * sinf(t.bearing * rad),
                           kt * cosf(a.trackDeg * rad) - s.gsKt * cosf(s.track * rad), kt * sinf(a.trackDeg * rad) - s.gsKt * sinf(s.track * rad),
                           t.relativeFt, (a.hasRate ? a.rateFpm : 0) - (s.vs ? s.vsFpm : 0)};
      seconds = traffic::threatSeconds(e, limits);
      t.parting = e.northNm * e.northKt + e.eastNm * e.eastKt > 0;
    }
    a.judged(isfinite(seconds), now);
    if (!watch) a.alerted = false;
    t.alerted = a.alerted, t.told = a.told;
    memcpy(t.call, a.call, sizeof(t.call));
    if (t.alerted) {
      float in = isfinite(seconds) ? seconds : 60;
      if (a.icao == trafficAlert.icao) told = t, toldS = in;
      if (in < soonestS) soonest = t, soonestS = in;
    }
    // Nearest first.
    int at = trafficTargetCount++;
    for (; at > 0 && t.nm < trafficTargets[at - 1].nm; at--) trafficTargets[at] = trafficTargets[at - 1];
    trafficTargets[at] = t;
  }
  tellTraffic(s, isfinite(soonestS) ? &soonest : nullptr, soonestS, isfinite(toldS) ? &told : nullptr, toldS);
}
inline uint16_t trafficColour(const TrafficTarget& t) {
  return t.alerted ? amber : trafficInk;
}
// The symbol, `angle` radians clockwise from up, in a dark edge that holds it on snow and on the map.
void trafficSymbol(float x, float y, float size, float angle, bool filled, uint16_t c, unsigned a = opaque) {
  static const float arrow[] = {0, -1.25f, .95f, 1, 0, .5f, -.95f, 1}, diamond[] = {0, -1, .8f, 0, 0, 1, -.8f, 0};
  bool turned = isfinite(angle);
  const float* shape = turned ? arrow : diamond;
  float co = turned ? cosf(angle) : 1, si = turned ? sinf(angle) : 0, q[8], under[8];
  for (int i = 0; i < 4; i++) {
    float px = shape[2 * i] * size, py = shape[2 * i + 1] * size;
    q[2 * i] = x + px * co - py * si, q[2 * i + 1] = y + px * si + py * co;
    under[2 * i] = x + (q[2 * i] - x) * 1.35f, under[2 * i + 1] = y + (q[2 * i + 1] - y) * 1.35f;
  }
  // The arrowhead's notch makes it two triangles.
  auto solid = [&](const float* p, uint16_t colour, unsigned alpha) {
    const float right[] = {p[0], p[1], p[2], p[3], p[4], p[5]}, left[] = {p[0], p[1], p[4], p[5], p[6], p[7]};
    polygon(right, 3, colour, alpha);
    polygon(left, 3, colour, alpha);
  };
  solid(under, night, a * 3 / 4);
  if (filled) solid(q, c, a);
  else
    for (int i = 0; i < 4; i++) stroke(q[2 * i], q[2 * i + 1], q[(2 * i + 2) % 8], q[(2 * i + 3) % 8], .7f, c, a);
}

// ---- The moving map -------------------------------------------------------------------------
struct TrafficMark {
  float x, y;
  int16_t labelX, labelY;
  uint8_t target;
  bool labelled;
};
TrafficMark trafficMarks[traffic::Table::most];
int trafficMarkCount = 0;
inline bool named(const TrafficTarget& t) { return t.level || t.alerted || t.icao == trafficShown; }
// The aircraft on the map nearest a finger, within `reach2` (the square of the pixels), which becomes how near it is; 0 none.
uint32_t trafficAt(int x, int y, float& reach2) {
  uint32_t icao = 0;
  for (int i = 0; i < trafficMarkCount; i++) {
    float dx = trafficMarks[i].x - x, dy = trafficMarks[i].y - y;
    if (dx * dx + dy * dy < reach2) reach2 = dx * dx + dy * dy, icao = trafficTargets[trafficMarks[i].target].icao;
  }
  return icao;
}
// With the map's layout, before its places: an aircraft's words are not left out for an aerodrome's.
void layoutMapTraffic() {
  trafficMarkCount = 0;
  const MapFrame& v = mapFrame;
  for (int i = 0; i < trafficTargetCount; i++) {
    const TrafficTarget& t = trafficTargets[i];
    if (!t.airborne && mapRangeNm() > 5) continue;  // On an aerodrome's aprons, only with the aerodrome in the picture.
    float x, y;
    v.at(t.latitude, t.longitude, x, y);
    if (!onMap(x, y)) continue;
    TrafficMark& m = trafficMarks[trafficMarkCount++];
    m = {x, y, 0, 0, uint8_t(i), false};
    reserve(int(x) - dp(8), int(y) - dp(8), dp(16), dp(16));
  }
  for (int i = 0; i < trafficMarkCount; i++) {
    TrafficMark& m = trafficMarks[i];
    const TrafficTarget& t = trafficTargets[m.target];
    int wide1 = named(t) ? textWidth(b12, t.call) : 0, wide2 = textWidth(b13s, trafficHeight(t)) + (t.trend ? trendRoom : 0), w = (wide1 > wide2 ? wide1 : wide2) + 4, h = dp(27);
    if (w < 8) continue;
    // To its right always: words that change sides as the map moves draw the eye for nothing.
    int left = int(m.x) + (t.icao == trafficShown ? dp(16) : dp(11));  // Clear of its ring.
    if (!freeBox(left, int(m.y) - h / 2, w, h)) continue;
    m.labelled = true, m.labelX = int16_t(left + 2), m.labelY = int16_t(m.y);
  }
}
void drawMapTraffic() {
  const MapFrame& v = mapFrame;
  for (int i = 0; i < trafficMarkCount; i++) {
    const TrafficMark& m = trafficMarks[i];
    const TrafficTarget& t = trafficTargets[m.target];
    // Where it will be in a minute.
    float angle = isfinite(t.track) ? v.screenAngle(t.track) : NAN, ahead = t.speedKt / 60.f * v.ppn;
    if (isfinite(angle) && t.airborne && ahead > dp(14))
      line(m.x + sinf(angle) * dp(10), m.y - cosf(angle) * dp(10), m.x + sinf(angle) * ahead, m.y - cosf(angle) * ahead, trafficColour(t), 16);
    trafficSymbol(m.x, m.y, dp(7.f), angle, t.near || t.alerted, trafficColour(t), t.airborne && named(t) ? opaque : 18);
    if (t.icao == trafficShown) circle(m.x, m.y, dp(13), ice, opaque, 1);
    if (!m.labelled) continue;
    if (!rowsVisible(m.labelY - dp(16), m.labelY + dp(16))) continue;
    auto words = [&](const Font& f, int y, const char* s, unsigned a) {
      int x = m.labelX;
      textMid(f, x + 1, y + 1, s, night);
      textMid(f, x, y, s, trafficColour(t), Left, 0, a);
      return x + textWidth(f, s);
    };
    if (named(t)) words(b12, m.labelY - dp(7), t.call, 24);
    int y = m.labelY + (named(t) ? dp(6) : 0);
    trendArrow(words(b13s, y, trafficHeight(t), named(t) ? opaque : 20) + dp(5.f), y, t.trend, trafficColour(t));
  }
}

// ---- The outside view -----------------------------------------------------------------------
// Where each is to be looked for, as the terrain and its signs are placed: by our true heading and attitude. Nothing
// without them, nor by a position that is not from GPS now, nor without both heights: one put on the horizon for want of its height would be looked for there.
// From the symbol's middle to its words, and to the middle of each of the two lines above and below its level: far enough
// apart that the horizon and our own wings, level with an aircraft at our height, pass between them.
constexpr int trafficWordsOff = dp(13), trafficLineOff = dp(9);
void placeTrafficOnView(const Shown& s, const Attitude& att) {
  static uint32_t hadWords[trafficViewMost];  // Those that had their words in the frame before.
  static int hadCount = 0;
  trafficOnViewCount = 0;
  float heading = trueHeadingOf(s);
  if (!isfinite(heading) || !s.place || s.placeSource != PositionSource::Gps) return;
  int named = 0;
  // Those near our height first, then the others, the nearest first in each.
  for (int k = 0; k < 2 * trafficTargetCount && trafficOnViewCount < trafficViewMost; k++) {
    int i = k % trafficTargetCount;
    const TrafficTarget& t = trafficTargets[i];
    bool level = t.level || t.alerted;
    if (level == (k >= trafficTargetCount)) continue;
    if (!t.airborne || !isfinite(t.relativeFt) || !(t.nm < trafficViewNm) || t.nm < .02f) continue;
    float off = remainderf(t.bearing - heading, 360);
    if (fabsf(off) > 62) continue;
    float a = off * .0174532925f, x, y;
    att.screen(focal * tanf(a), -focal * t.relativeFt / (t.nm * 6076.12f * cosf(a)), x, y);
    int left = speedSheet.x + speedSheet.w + dp(6), right = altitudeSheet.x - dp(6);
    if (x < left || x > right || y < dp(66) || y > barTop - dp(10)) continue;
    TrafficOnView& v = trafficOnView[trafficOnViewCount++];
    v = {x, y, dp(8.f) - dp(3.f) * t.nm / trafficViewNm, 0, 0, uint8_t(i)};
    if (named >= (level ? trafficNamed : trafficNamedFar)) continue;
    // Its two lines, to its right always and level with it. They used to go wherever there was room, and jumped about the
    // symbol as the unit was turned (28 December 2026). What is in their way does not move them: the ladder, the marker and
    // the box are drawn over them, and the altitude's panel cuts them off. Only a nearer aircraft's words or symbol put
    // them out, and they come back once clear of it by a margin, so that they do not blink at its edge.
    int wide1 = textWidth(b13s, *t.call ? t.call : "Traffic"), wide2 = textWidth(b13s, "19.9 NM  +99") + trendRoom;
    int l = int(lroundf(x)) + trafficWordsOff, w = wide1 > wide2 ? wide1 : wide2, cy = int(lroundf(y)) - trafficLineOff;
    bool had = false;
    for (int k = 0; k < hadCount; k++) had |= hadWords[k] == t.icao;
    int margin = had ? 0 : dp(6);
    bool clear = true;
    for (int k = 0; k < trafficOnViewCount - 1 && clear; k++) {
      const TrafficOnView& o = trafficOnView[k];
      clear = !o.labelY || abs(l - o.labelX) >= w + margin || abs(cy - o.labelY) >= 2 * trafficLineOff + dp(13) + margin;
      clear = clear && (o.x < l - dp(6) - margin || o.x > l + w + dp(6) + margin || fabsf(o.y - y) > trafficLineOff + dp(13) + margin);
    }
    if (!clear) continue;
    v.labelX = int16_t(l), v.labelY = int16_t(cy);
    named++;
  }
  hadCount = 0;
  for (int i = 0; i < trafficOnViewCount; i++)
    if (trafficOnView[i].labelY) hadWords[hadCount++] = trafficTargets[trafficOnView[i].target].icao;
}
void drawTrafficOnView() {
  for (int i = trafficOnViewCount - 1; i >= 0; i--) {  // The nearest last, over the rest.
    const TrafficOnView& v = trafficOnView[i];
    const TrafficTarget& t = trafficTargets[v.target];
    // From here its way across the view is not its track: a diamond, whichever way it goes.
    if (rowsVisible(int(v.y) - dp(14), int(v.y) + dp(14))) trafficSymbol(v.x, v.y, t.alerted ? dp(9.f) : v.size, NAN, t.near || t.alerted, trafficColour(t), t.level || t.alerted ? opaque : 18);
    // A finger on it opens its card (TrafficScreen.h), where nothing over the view is in the way.
    int touchX, touchY;
    // The waypoint's mark keeps its own: an aircraft beside it is opened from the list.
    auto onCourse = [&] {
      for (unsigned k = 0; k < targetCount; k++) {
        const Target& o = targets[k];
        if (o.action == GoToWaypoint && o.x < touchX + 60 && touchX < o.x + o.w && o.y < touchY + 60 && touchY < o.y + o.h) return true;
      }
      return false;
    };
    if (!drawer && waypointTouch(int(v.x), int(v.y), touchX, touchY) && !onCourse()) trafficTouched[i] = t.icao, target(touchX, touchY, 60, 60, TrafficTap, i);
    if (!v.labelY || !rowsVisible(v.labelY - dp(12), v.labelY + 2 * trafficLineOff + dp(12))) continue;
    auto words = [&](int y, const char* line) {
      for (const auto& at : haloRound) textMid(b13s, v.labelX + at[0], y + at[1], line, night, Left, 0, 20);
      textMid(b13s, v.labelX, y, line, trafficColour(t), Left, 0, t.level || t.alerted ? opaque : 22);
    };
    words(v.labelY, *t.call ? t.call : "Traffic");
    // TRAFFIC's own line gives this one's distance and height: under its call here they lay across our own wing just as it
    // was to be looked for.
    if (trafficAlert.on && t.icao == trafficAlert.icao) continue;
    const char* where = fmt("%.1f NM  %s", t.nm, trafficHeight(t));
    words(v.labelY + 2 * trafficLineOff, where);
    trendArrow(v.labelX + textWidth(b13s, where) + dp(5.f), v.labelY + 2 * trafficLineOff, t.trend, trafficColour(t));
  }
}

// ---- The chip -------------------------------------------------------------------------------
// At the foot of the outside view across from the GPS chip, and drawn as it is: its name, as the outside air has its, and
// how many aircraft are heard. It had the arrowhead for a symbol and the near one's distance beside the count until
// 28 December 2026, and read as pointing at it; that one is NEARBY TRAFFIC's now. Amber with TRAFFIC, and when the
// receiver that answered does no more. A tap opens the list (TrafficScreen.h).
struct TrafficChip {
  bool shown = false, count = false;
  uint16_t colour = ink;
  const char* words = "";
  int heard = 0;
};
TrafficChip trafficChip(const Shown& s) {
  TrafficChip c;
  c.shown = s.sim ? simTraffic.from != SimTraffic::Off : TH_CABIN2 || trafficBaud;
  if (!c.shown) return c;
  if (!s.sim && !trafficBaud) {
    bool lost = trafficHeard.lineAt != 0;
    c.colour = lost ? amber : dim, c.words = lost ? "NO DATA" : "NO RECEIVER";
    return c;
  }
  c.count = true;
  c.heard = trafficTable(s).count(frameNow);
  for (const traffic::Aircraft& a : trafficTable(s).list) c.heard -= !s.sim && ownShip.icao && a.icao == ownShip.icao && trafficTable(s).live(a, frameNow);
  if (trafficAlert.on) c.colour = amber;
  return c;
}
inline int trafficChipWidth(const TrafficChip& c) {
  int w = dp(8) + textWidth(b12, "TRAFFIC", 1.3f);
  if (c.count) w += dp(6) + textWidth(flightFigures, fmt("%d", c.heard));
  if (*c.words) w += dp(6) + textWidth(listWords, c.words, 1.3f);
  return w + dp(9);
}
int trafficChipRight(const Shown& s) {
  const TrafficChip c = trafficChip(s);
  return c.shown ? viewLeft + trafficChipWidth(c) + dp(8) : viewLeft;
}
void drawTrafficChip(const Shown& s) {
  const TrafficChip c = trafficChip(s);
  if (!c.shown) return;
  int w = trafficChipWidth(c), x = viewLeft, y = gpsChipMid - gpsChipH / 2;
  target(x - dp(6), y + gpsChipH + dp(4) - gpsTouchH, w + dp(12), gpsTouchH, OpenTraffic);
  if (!rowsVisible(y - 2, y + gpsChipH + 2)) return;  // The symbol's dark edge reaches a pixel past it.
  box(x, y, w, gpsChipH, night, 24);
  box(x, y, w, gpsChipH, c.colour == amber ? amber : white, c.colour == amber ? 20 : 6, 1);
  int at = x + dp(8);
  at = textMid(b12, at, gpsChipMid + 1, "TRAFFIC", c.colour == amber ? amber : dim, Left, 1.3f);
  if (c.count) at = textMid(flightFigures, at + dp(6), gpsChipMid, fmt("%d", c.heard), ink, Left);
  if (*c.words) textMid(listWords, at + dp(6), gpsChipMid + 1, c.words, c.colour, Left, 1.3f);
}
