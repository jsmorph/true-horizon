#pragma once
// The aircraft page: every aircraft the ADS-B receiver hears, and the chosen one in full.
//
// It is Direct-to's page again: the list at the left, nearest first, each row with an arrow to where it is from the nose,
// and the chosen one's card at the right. Opened by the traffic chip, by Settings, Systems, Traffic, or by a tap on an
// aircraft on the outside view or the map, which is then the one chosen.
//
// An aircraft that sends no position cannot be drawn or warned of. This is the one place it is seen, under the rest.
constexpr int trafficRows = 8, trafficRowPitch = (H - headH) / trafficRows;
constexpr uint32_t trafficSortMs = 3000;  // Between sorts, so that a row holds still under a finger.
struct TrafficPageState {
  uint32_t order[traffic::Table::most] = {};
  int count = 0, unplaced = 0, first = 0;  // `first`: the page of the list, from 0.
  uint32_t chosen = 0, sortedAt = 0, alerted = 0;
  bool seek = false;  // The chosen one's page is to be turned to.
  bool sends = false;  // The card: everything else it sends, in place of how it flies.
  int rowW = directSplit;
};
TrafficPageState trafficPage;
inline int trafficRowPages() { return trafficPage.count ? (trafficPage.count + trafficRows - 1) / trafficRows : 1; }

inline const traffic::Aircraft* heardAircraft(uint32_t icao) {
  for (const traffic::Aircraft& a : trafficTable(shown).list)
    if (a.at && a.icao == icao) return &a;
  return nullptr;
}
inline const TrafficTarget* placedAircraft(uint32_t icao) {
  for (int i = 0; i < trafficTargetCount; i++)
    if (trafficTargets[i].icao == icao) return &trafficTargets[i];
  return nullptr;
}
void openTrafficPage(uint32_t icao) {
  trafficReturn = page == MapPage || page == Settings ? page : Instrument;
  page = TrafficPage;
  editor.open = NoEditor;
  trafficPage.chosen = icao;
  trafficPage.sortedAt = 0, trafficPage.first = 0;
  trafficPage.seek = icao, trafficPage.sends = false;
}
// Once a frame while the page is up.
void prepareTrafficPage(uint32_t now) {
  TrafficPageState& p = trafficPage;
  uint32_t alerted = trafficAlert.on ? trafficAlert.icao : 0;
  if (!p.sortedAt || now - p.sortedAt >= trafficSortMs || alerted != p.alerted) {
    p.sortedAt = now ? now : 1, p.alerted = alerted;
    p.count = p.unplaced = 0;
    float keys[traffic::Table::most];
    const traffic::Table& table = trafficTable(shown);
    float ourFt = ourPressureFt(shown);
    for (const traffic::Aircraft& a : table.list) {
      if (!table.live(a, now) || (!shown.sim && a.icao == ownShip.icao)) continue;
      const TrafficTarget* t = placedAircraft(a.icao);
      // TRAFFIC's first, then by distance; then those that cannot be placed, by height against ours.
      float key = t && t->alerted ? -1 : t && isfinite(t->nm) ? t->nm
                  : 1e5f + (a.hasAltitude ? fabsf(a.altitudeFt - (isfinite(ourFt) ? ourFt : 0)) : 1e6f);
      p.unplaced += !t;
      int at = p.count++;
      for (; at > 0 && key < keys[at - 1]; at--) keys[at] = keys[at - 1], p.order[at] = p.order[at - 1];
      keys[at] = key, p.order[at] = a.icao;
    }
    // The nearest to begin with. After that the one chosen stays, though it is heard no more.
    if (!p.chosen && p.count) p.chosen = p.order[0];
    if (p.seek)
      for (int i = 0; i < p.count; i++)
        if (p.order[i] == p.chosen) p.first = i / trafficRows, p.seek = false;
  }
  if (p.first >= trafficRowPages()) p.first = trafficRowPages() - 1;
  p.rowW = trafficRowPages() > 1 ? directSplit - pagerW : directSplit;
}
inline const char* aircraftName(const traffic::Aircraft& a) { return *a.call ? a.call : fmt("%06lX", (unsigned long)a.icao); }
// Its height against ours in feet, to the hundred: "+1,300 ft". Its own altitude without ours.
inline const char* heightWords(const traffic::Aircraft& a, float ourFt) {
  if (!a.hasAltitude) return DASH " " DASH;
  if (!isfinite(ourFt)) return fmt("%s ft", thousands(a.altitudeFt));
  long feet = lroundf((a.altitudeFt - ourFt) / 100) * 100;
  return !feet ? "Level" : fmt("%s%s ft", feet > 0 ? "+" : MINUS, thousands(labs(feet)));
}
// Where to look: by the clock from the nose; its bearing without a heading or a track.
inline const char* whereWords(const TrafficTarget& t) {
  float nose = trafficNose(shown);
  return isfinite(nose) ? fmt("%d o'clock", trafficClock(t.bearing - nose)) : bearingText(t.bearing);
}
inline int trendOf(const traffic::Aircraft& a) { return a.hasRate && abs(a.rateFpm) >= 500 ? (a.rateFpm > 0 ? 1 : -1) : 0; }

void drawTrafficRow(int row) {
  const TrafficPageState& p = trafficPage;
  int i = p.first * trafficRows + row;
  if (i >= p.count) return;
  constexpr int pitch = trafficRowPitch, x = dp(76), upper = pitch * 3 / 7 + (wide ? 2 : 0), lower = pitch * 3 / 4 + (wide ? 4 : 2);
  int y = headH + 1 + row * pitch;
  target(directListX, y, p.rowW, pitch, TrafficRow, row);
  if (!rowsVisible(y, y + pitch)) return;
  const traffic::Aircraft* a = heardAircraft(p.order[i]);
  if (!a) return;
  const TrafficTarget* t = placedAircraft(a->icao);
  bool alerted = t && t->alerted, gone = !trafficTable(shown).live(*a, frameNow);
  uint16_t c = gone ? faint : alerted ? amber : ink;
  rowGround(directListX, y, p.rowW, pitch - 1, a->icao == p.chosen);
  LegNow there{false, NAN, NAN, NAN, NAN, NAN};
  float nose = trafficNose(shown);
  if (t && isfinite(t->bearing)) {
    there.bearing = t->bearing;
    if (isfinite(nose)) there.turn = remainderf(t->bearing - nose, 360);
  }
  bearingDial(dp(38), y + pitch / 2, there, gone ? faint : t ? trafficColour(*t) : faint);
  int right = directSplit - pagerW - dp(14), middle = dp(332);
  text(k22, x, y + upper, aircraftName(*a), c);
  const char* trouble = a->hasSquawk ? traffic::squawkMeaning(a->squawk) : nullptr;
  float ourFt = ourPressureFt(shown);
  int trend = trendOf(*a);
  const char* height = heightWords(*a, ourFt);
  text(rowFigures, middle - trendRoom, y + upper - 1, height, a->hasAltitude ? c : faint, Right);
  trendArrow(middle - dp(3.f), y + upper - dp(6), trend, c);
  const char* altitude = !a->airborne ? "On the ground" : a->hasAltitude && isfinite(ourFt) ? fmt("%s ft", thousands(a->altitudeFt)) : "";
  text(barWords, middle - trendRoom, y + lower, altitude, dim, Right);
  textFit(barWords, x, y + lower, middle - trendRoom - textWidth(barWords, altitude) - dp(12) - x, trouble ? trouble : traffic::kindName(a->category),
          trouble ? amber : dim);
  if (t && isfinite(t->nm)) {
    int unit = right - textWidth(b12, "NM", 1);
    text(b12, unit, y + upper, "NM", dim, Left, 1);
    text(k22, unit - dp(5), y + upper, milesText(t->nm), c, Right);
    text(barWords, right, y + lower, whereWords(*t), dim, Right);
  } else {
    text(k22, right, y + upper, DASH " " DASH, faint, Right);
    text(barWords, right, y + lower, t ? "We have none" : "No position", faint, Right);
  }
}

// Where it is and the way it goes, from above, the nose up: ourselves in the middle, and the ring's distance at its foot.
void trafficPlot(int cx, int cy, int radius, const TrafficTarget& t) {
  static constexpr int rings[] = {1, 2, 5, 10, 20, 40, 80, 160, 320};
  int ring = 0;
  while (ring < 8 && rings[ring] < t.nm) ring++;
  float nose = trafficNose(shown), up = isfinite(nose) ? nose : 0, scale = float(radius) / rings[ring];
  circle(cx, cy, radius, white, 5, .8f);
  circle(cx, cy, radius * .5f, white, 3, .6f);
  for (int k = 0; k < 12; k++) {
    float a = k * 30 * .0174532925f, in = radius - (k % 3 ? dp(3) : dp(6));
    stroke(cx + in * sinf(a), cy - in * cosf(a), cx + radius * sinf(a), cy - radius * cosf(a), .6f, white, k % 3 ? 8 : 14);
  }
  if (!isfinite(nose)) label(cx, cy - radius - dp(4), "N", faint, Centre);
  trafficSymbol(cx, cy, dp(6.f), 0, true, isfinite(nose) ? ink : dim);
  float b = (t.bearing - up) * .0174532925f, x = cx + sinf(b) * t.nm * scale, y = cy - cosf(b) * t.nm * scale;
  float way = isfinite(t.track) ? (t.track - up) * .0174532925f : NAN, minute = t.speedKt / 60.f * scale;
  if (isfinite(way) && minute > dp(9)) {
    float reach = fminf(minute, radius * .8f);
    line(x, y, x + sinf(way) * reach, y - cosf(way) * reach, trafficColour(t), 18);
  }
  trafficSymbol(x, y, dp(7.f), way, t.near || t.alerted, trafficColour(t));
  label(cx, cy + radius + dp(13), fmt("%d NM", rings[ring]), faint, Centre);
}
// How near it will come, both going on as they are now. The phone is sent the same (PhoneLink.h).
enum class Pass : uint8_t { Unknown, Keeping, Away, Late, Coming };
Pass passOf(const traffic::Aircraft& a, const TrafficTarget& t, float& nm, float& seconds) {
  const Shown& s = shown;
  if (!a.airborne || !a.hasTrack || !a.hasSpeed || !isfinite(t.nm) || !s.gs || (!s.trk && s.gsKt >= 5)) return Pass::Unknown;
  const float rad = .0174532925f, ourKt = s.trk ? s.gsKt : 0, ourWay = s.trk ? s.track * rad : 0;
  traffic::Encounter e{t.nm * cosf(t.bearing * rad), t.nm * sinf(t.bearing * rad), a.speedKt * cosf(a.trackDeg * rad) - ourKt * cosf(ourWay),
                       a.speedKt * sinf(a.trackDeg * rad) - ourKt * sinf(ourWay)};
  if (!traffic::closest(e, nm, seconds)) return Pass::Keeping;
  return seconds <= 0 ? Pass::Away : seconds > 1200 ? Pass::Late : Pass::Coming;
}
const char* passWords(const traffic::Aircraft& a, const TrafficTarget& t, uint16_t& colour) {
  float nm, seconds;
  colour = dim;
  switch (passOf(a, t, nm, seconds)) {
    case Pass::Keeping: return "Keeping its distance";
    case Pass::Away: return "Going away";
    case Pass::Late: return "Passes in over 20 min";
    case Pass::Coming: colour = ink; return fmt("Passes %s NM away, in %s", milesText(nm), durationText(uint32_t(seconds) * 1000));
    default: return "";
  }
}
void trafficCard() {
  constexpr int l = directInk0, r = directInk1, top = headH, keysY = H - dp(52), split = directSplit + dp(136);
  const TrafficPageState& p = trafficPage;
  const traffic::Aircraft* a = p.chosen ? heardAircraft(p.chosen) : nullptr;
  if (!a) {
    if (p.chosen) text(b15, l, top + dp(40), "No longer heard", dim);
    return;
  }
  const TrafficTarget* t = placedAircraft(a->icao);
  uint32_t age = frameNow - a->at;
  bool gone = !trafficTable(shown).live(*a, frameNow), where = !gone && t && isfinite(t->nm);
  key(directSplit, keysY, split - directSplit + 1, H - keysY, "All it sends", TrafficDetail, 0, p.sends ? Selected : Plain);
  key(split, keysY, W - split, H - keysY, "Show on map", TrafficOnMap, 0, where ? Plain : Disabled);
  if (!rowsVisible(top, keysY)) return;

  const char* name = aircraftName(*a);
  text(barWords, l, top + dp(21), traffic::kindName(a->category), dim);
  text(k29, l, top + dp(53), name, t && t->alerted ? amber : ink);
  const char* state = gone ? fmt("Lost %s ago", durationText(age)) : t && t->alerted ? "TRAFFIC" : !a->airborne ? "On the ground" : "";
  text(barWordsS, r, top + dp(24), state, gone ? dim : t && t->alerted ? amber : dim, Right);
  const char* trouble = a->hasSquawk ? traffic::squawkMeaning(a->squawk) : nullptr;
  if (trouble) text(barWordsS, r, top + dp(50), trouble, amber, Right);
  hline(l, r, top + dp(64));

  int y = p.sends ? top + dp(86) : top + dp(251);
  auto row = [&](const char* n, const char* v, uint16_t c = ink) {
    flightRow(l, r, y, n, v, *v ? c : faint);
    y += dp(29);
  };
  const char* none = DASH " " DASH;
  const char* squawk = a->hasSquawk ? fmt("%04o", unsigned(a->squawk)) : none;
  if (p.sends) {
    uint32_t placeAge = (frameNow - a->placedAt) / 1000;
    row("ICAO address", fmt("%06lX", (unsigned long)a->icao));
    row("Squawk", squawk, trouble ? amber : ink);
    char place[32];
    if (a->placed) formatPosition(place, sizeof(place), a->latitude, a->longitude, DEG);
    textFit(barWords, l, y, dp(70), "Position", dim);
    text(faceFor(r - l - dp(70), a->placed ? place : none, rowFigures, b15s), r, y, a->placed ? place : none, a->placed ? ink : faint, Right);
    rule(l, r, y + dp(12)), y += dp(29);
    int metres = a->accuracyM();
    row("Position accuracy", !a->placed || !metres ? none : metres >= 1852 ? fmt("%.0f NM", metres / 1852.f) : fmt("%d m", metres));
    row("Position age", a->placed ? fmt("%lu s", (unsigned long)placeAge) : none);
    row("GPS altitude", a->hasGpsAltitude ? fmt("%s ft", thousands(a->gpsAltitudeFt)) : none);
    row("Last heard", age < 1500 ? "Now" : fmt("%s ago", durationText(age)));
    row("Signal", a->signalDbm ? fmt("%s%d dBm " DOT " %u a second", MINUS, -a->signalDbm, unsigned(gone ? 0 : a->frames)) : none);
    row("ADS-B version", a->placed ? fmt("%u", unsigned(a->version)) : none);
    const char* says = a->flags & traffic::Aircraft::Resolution ? "TCAS climb or descent" : a->flags & traffic::Aircraft::Ident ? "Ident"
                       : a->flags & traffic::Aircraft::Military ? "Military" : a->lengthM ? fmt("%u x %u m", a->lengthM, a->widthM) : nullptr;
    if (says) row("Also", says);
    return;
  }
  // Where it is: the plot, and beside it what it says in words, as it would be told over the radio.
  float ourFt = ourPressureFt(shown);
  constexpr int x1 = directInk0 + dp(148);
  auto figure = [&](int at, const char* n, const char* v, uint16_t c) {
    int x = where ? x1 : l;
    label(x, top + at, n, faint);
    return text(k22, x, top + at + dp(22), v, c);
  };
  if (where) {
    trafficPlot(l + dp(62), top + dp(136), dp(54), *t);
    figure(dp(82), "LOOK", whereWords(*t), ink);
    int end = figure(dp(124), "DISTANCE", milesText(t->nm), ink);
    text(b12, end + dp(5), top + dp(146), "NM", dim, Left, 1);
    uint16_t c;
    const char* pass = passWords(*a, *t, c);
    text(barWords, l, top + dp(222), pass, c);
  } else {
    text(barWords, l, top + dp(92), gone ? "Not heard now" : t ? "We have no position" : "It sends no position", gone ? dim : ink);
    if (!gone) {
      text(barWords, l, top + dp(118), "It is not on the map or the outside view,", dim);
      text(barWords, l, top + dp(138), "and TRAFFIC cannot warn of it.", dim);
    }
  }
  if (!gone && a->hasAltitude) {
    int at = where ? dp(166) : dp(176), end = figure(at, isfinite(ourFt) ? "HEIGHT FROM OURS" : "ALTITUDE", heightWords(*a, ourFt), ink);
    trendArrow(end + dp(9.f), top + at + dp(14), trendOf(*a), ink);
  }
  hline(l, r, top + dp(232));
  row("Altitude", a->hasAltitude ? fmt("%s ft", thousands(a->altitudeFt)) : none);
  row("Vertical speed", a->hasRate ? fmt("%s%s fpm", a->rateFpm > 0 ? "+" : "", thousands(a->rateFpm)) : none);
  row("Track", a->hasTrack ? bearingText(a->trackDeg) : none);
  row("Groundspeed", a->hasSpeed ? fmt("%d kt", a->speedKt) : none);
  row("Squawk", squawk, trouble ? amber : ink);
}
void drawTrafficPage() {
  targetCount = 0;
  backdrop();
  const TrafficPageState& p = trafficPage;
  bool answers = shown.sim || trafficBaud;
  const char* about = !answers ? "No receiver answers" : !p.count ? "Listening" : p.unplaced ? fmt("%d heard, nearest first " DOT " %d with no position", p.count, p.unplaced)
                                                                                       : fmt("%d heard, nearest first", p.count);
  pageHead("TRAFFIC", shown.sim ? fmt("Simulated " DOT " %d heard, nearest first", p.count) : about, CloseTraffic, closeX, answers ? dim : amber);
  vline(directSplit, headH + 1, H);
  if (!p.count) {
    text(k22, directSplit / 2, dp(210), "No aircraft heard", dim, Centre);
    text(barWords, directSplit / 2, dp(238), "One without ADS-B is never heard. Look outside.", faint, Centre);
  }
  for (int row = 0; row < trafficRows; row++) drawTrafficRow(row);
  listPager(directSplit - pagerW, headH, H, p.first, trafficRowPages(), TrafficPageStep);
  trafficCard();
}
// The chosen aircraft on the map: ringed, and the range the least that holds it. One farther than the map reaches is gone to.
void showTrafficOnMap() {
  const TrafficTarget* t = placedAircraft(trafficPage.chosen);
  if (!t || !isfinite(t->nm)) return;
  float nm = t->nm, bearing = t->bearing, track = shown.trk ? shown.track : 0;
  openMap();
  trafficShown = trafficPage.chosen;
  // Track up, there is less than half as much of the map behind us as ahead.
  float back = mapState.up == TrackUp ? -nm * cosf((bearing - track) * .0174532925f) : 0, needs = fmaxf(nm, back * 2.6f);
  int range = 0;
  while (range < mapRangeCount - 1 && mapRanges[range] < needs) range++;
  mapState.range = range;
  if (mapRanges[range] >= needs) return;
  mapState.panned = true;
  mapState.panEast = nm * sinf(bearing * .0174532925f), mapState.panNorth = nm * cosf(bearing * .0174532925f);
}
