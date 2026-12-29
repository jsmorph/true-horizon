#pragma once
// One approach, in full: everything needed to fly it with nothing else in the cockpit. A rail of tabs on the
// left, as Settings has; the approach's name and the key that flies it stay at the top of every tab.
//
//   Brief     what a pilot briefs before starting: navaid and its Morse, course and path, minimums for this
//             aircraft's category, the final approach fix, the touchdown zone, the runway, the safe altitude,
//             the frequencies to use, and the missed approach.
//   Legs      every leg of the chosen way in, the final and the missed approach: fix, course, distance,
//             altitude with the chart's marks, speed limits and turns.
//   Profile   the final drawn side on from the coded legs: fixes, altitudes, the path, the minimums and the
//             way out; the descent rate and the time to the missed approach point for each groundspeed; the
//             notes the plate prints in its profile and plan view.
//   Minimums  every line for every category, this aircraft's in gold, heights above the touchdown zone, and
//             the plate's notes.
//   Missed    the missed approach in the plate's words, step by step from the coded legs, and its hold drawn.
//   Airport   the runways with their lights and glide-slope lights, and every frequency.
//
// Nothing here is a picture of the chart. Each figure comes from the plate's text, the FAA's coded procedure
// (CIFP) or its airport data (NASR), packed by tools/plates/pack.py.

namespace brief {
using namespace approachpack;

constexpr int left = slotW, right = W, width = right - left;  // The content, right of the rail's line.
// The minimums and the missed approach, ordinary parts of the plate, in ice as on the bar and the banners
// (docs/systems/flight-display.md, One language): amber is for what is wrong. The 5-inch glass keeps its amber.
constexpr uint16_t briefTold = wide ? ice : amber;
// A part of a tab: no plate, only the hairlines that divide it from the part under it and the one beside it.
inline void pane(int x, int y, int w, int h) {
  bool last = y + h >= H - dp(12), across = x + w >= right - dp(8);
  if (!last) hline(x <= left + dp(8) ? left + 1 : x - dp(4), across ? W : x + w + dp(4), y + h + dp(3));
  if (!across) vline(x + w + dp(4), y <= dp(64) ? headH + 1 : y - dp(4), last ? H : y + h + dp(3));
}

// ---- Words ---------------------------------------------------------------------------------------------
// A VHF frequency as charts print it: "128.65", "127.175", "128.50".
inline const char* mhz(uint16_t khz) {
  unsigned whole = 100 + khz / 1000, part = khz % 1000;
  return part % 10 ? fmt("%u.%03u", whole, part) : fmt("%u.%02u", whole, part / 10);
}
inline const Runway* runwayOf(const Airport& a, const Approach& p) {
  return p.runway >= 0 && p.runway < int(a.block->runways) ? &a.runways[p.runway] : nullptr;
}
inline const char* runwayName(const Runway& r) {
  static char outs[2][5];
  char (&out)[5] = outs[glass::drawer];
  name<4>(out, r.name);
  return out;
}
inline const char* surfaceName(uint8_t s) {
  static const char* const names[] = {"", "Asphalt", "Concrete", "Asphalt-concrete", "Turf", "Gravel", "Dirt", "Water",
                                      "Snow", "Other surface"};
  return s < sizeof(names) / sizeof(*names) ? names[s] : "";
}
// "HIRL · REIL · TDZL · CL · PCL"
inline void lightsWords(char* out, size_t size, uint8_t lights) {
  static const char* const edge[] = {"", "HIRL", "MIRL", "LIRL", "Lit"};
  *out = 0;
  auto add = [&](const char* s) {
    if (*s) snprintf(out + strlen(out), size - strlen(out), "%s%s", *out ? " " DOT " " : "", s);
  };
  add((lights & EdgeLights) < 5 ? edge[lights & EdgeLights] : "");
  if (lights & Reil) add("REIL");
  if (lights & TouchdownZone) add("TDZL");
  if (lights & Centreline) add("CL");
  if (lights & PilotControlled) add("PCL");
}
inline const char* commLabel(uint8_t kind) {
  static const char* const names[] = {"", "ATIS", "CLNC", "GND", "TWR", "APP", "DEP", "CTAF", "UNICOM", "WX", "CTR", "RADIO"};
  return kind < sizeof(names) / sizeof(*names) ? names[kind] : "";
}

// Morse, as the ident is heard on the audio: an ILS's "I" is sent too.
inline const char* morseOf(char c) {
  static const char* const letters[26] = {".-",   "-...", "-.-.", "-..",  ".",   "..-.", "--.",  "....", "..",
                                          ".---", "-.-",  ".-..", "--",   "-.",  "---",  ".--.", "--.-", ".-.",
                                          "...",  "-",    "..-",  "...-", ".--", "-..-", "-.--", "--.."};
  static const char* const digits[10] = {"-----", ".----", "..---", "...--", "....-",
                                         ".....", "-....", "--...", "---..", "----."};
  if (c >= 'A' && c <= 'Z') return letters[c - 'A'];
  if (c >= '0' && c <= '9') return digits[c - '0'];
  return "";
}
// Each letter, then its dots and dashes. Returns where it ends.
inline int morse(int x, int y, const char* ident, uint16_t c) {
  for (const char* s = ident; *s; s++) {
    if (*s == '-' || *s == ' ') continue;
    char letter[2] = {*s, 0};
    x = text(barWordsS, x, y, letter, dim) + dp(5);
    for (const char* m = morseOf(*s); *m; m++) {
      if (*m == '.') {
        circle(x + 2, y - dp(4), dp(1.8f), c);
        x += dp(7);
      } else {
        fill(x, y - dp(5), dp(9), dp(3), c);
        x += dp(13);
      }
    }
    x += dp(9);
  }
  return x;
}

// Which way an altitude restriction goes, from its ARINC 424 code.
enum Sense : uint8_t { At, AtOrAbove, AtOrBelow, Between };
inline Sense senseOf(uint8_t kind) {
  switch (kind) {
    case '+': case 'H': case 'J': case 'V': case 'C': return AtOrAbove;
    case '-': case 'Y': return AtOrBelow;
    case 'B': return Between;
    default: return At;
  }
}
// An altitude as the chart prints it: a bar under "at or above", over "at or below", both for "at".
inline int marked(const Font& f, int x, int y, int alt, Sense sense, uint16_t c, Align align = Left) {
  const char* s = thousands(alt);
  int w = textWidth(f, s);
  int x0 = align == Right ? x - w : align == Centre ? x - w / 2 : x;
  text(f, x0, y, s, c);
  if (sense == AtOrAbove || sense == At) fill(x0, y + dp(3), w, 2, c);
  if (sense == AtOrBelow || sense == At) fill(x0, y - f.cap - dp(5), w, 2, c);
  return x0 + w;
}
// A leg's restriction: one figure, or "between" as the lower over the upper. Returns the left edge.
inline int legAltitude(const Font& f, int x, int y, const Leg& l, uint16_t c) {
  if (l.altitude1 == noAltitude) return x;
  Sense s = senseOf(l.altitudeKind);
  if (s == Between && l.altitude2 != noAltitude) {
    int w = textWidth(f, thousands(l.altitude1));
    marked(f, x, y, l.altitude1, AtOrBelow, c, Right);
    int end = x - w - dp(10);
    text(f, end + dp(3), y, DASH, dim, Right);
    marked(f, end - dp(8), y, l.altitude2, AtOrAbove, c, Right);
    return end - dp(8) - textWidth(f, thousands(l.altitude2));
  }
  marked(f, x, y, l.altitude1, s, c, Right);
  return x - textWidth(f, thousands(l.altitude1));
}
inline const char* roleTag(uint8_t roles) {
  return roles & FinalFix ? "FAF" : roles & MissedPoint ? "MAP" : roles & InitialFix ? "IAF" : roles & IntermediateFix ? "IF" : "";
}
// What a leg asks for where it ends at no fix; "" for a leg that ends at its fix.
inline const char* legAction(const Leg& l) {
  switch (l.pathTerm) {
    case CA: case FA: return "Climb";
    case VA: return "Heading, climb";
    case VI: return "Heading to intercept";
    case CI: return "Track to intercept";
    case VM: case FM: return "Heading, expect vectors";
    case VD: case CD: return "To the DME distance";
    case VR: case CR: return "To the radial";
    default: return "";
  }
}
// The note column: turn, fly-over, hold, arc, speed limit.
inline void legNote(char* out, size_t size, const Leg& l) {
  *out = 0;
  auto add = [&](const char* s) { snprintf(out + strlen(out), size - strlen(out), "%s%s", *out ? " " DOT " " : "", s); };
  bool hold = l.pathTerm == HM || l.pathTerm == HA || l.pathTerm == HF;
  if (hold) {
    add(l.roles & TurnLeft ? "Hold L" : "Hold R");
    if (l.length10) add(l.radius100 == 1 ? fmt("%g MIN", l.length10 / 10.f) : fmt("%g NM", l.length10 / 10.f));
  } else if (l.roles & (TurnLeft | TurnRight)) {
    add(l.roles & TurnLeft ? "L turn" : "R turn");
  }
  if (l.pathTerm == PT) add("Proc. turn");
  if (l.pathTerm == RF) add(fmt("Arc %.1f NM", l.radius100 / 100.f));
  if (l.pathTerm == AF) add("DME arc");
  if (l.pathTerm == DF && !(l.roles & (TurnLeft | TurnRight))) add("Direct");
  if (l.roles & FlyOver && !hold) add("Fly over");
  if (l.speedKt) add(fmt("%u KT", unsigned(l.speedKt)));
}
// The lines an approach has, as the minimums name them: "LPV " DOT " LNAV/VNAV " DOT " LNAV".
inline void lineNames(char* out, size_t size, const Airport& a, const Approach& p) {
  *out = 0;
  for (unsigned i = 0; i < p.minimumCount; i++) {
    char one[24];
    snprintf(one, sizeof(one), "%s", a.text(a.minimums[p.minimumFirst + i].label));
    if (strstr(one, "CIRCL")) continue;
    for (const char* tail : {" MDA", " DA"}) {
      size_t n = strlen(one), t = strlen(tail);
      if (n > t && !strcmp(one + n - t, tail)) one[n - t] = 0;
    }
    if (*one && !strstr(out, one)) snprintf(out + strlen(out), size - strlen(out), "%s%s", *out ? " " DOT " " : "", one);
  }
}
// A frequency's name without the facility's city: "SEATTLE APP 017-079 SEC" is "APP 017-079 SEC".
inline const char* commName(const char* name) {
  for (const char* word : {" APP", " DEP", " TWR", " TOWER", " GND", " CLNC", " CTR", " CENTER", " RADIO", " ATIS"}) {
    const char* at = strstr(name, word);
    size_t w = strlen(word);
    if (at && (at[w] == ' ' || !at[w])) return at + 1;
  }
  return name;
}
inline bool timedHold(const Leg& l) {
  return (l.pathTerm == HM || l.pathTerm == HA || l.pathTerm == HF) && l.radius100 == 1;
}

// The minimum for this aircraft's category on a line: altitude, visibility, and height above the touchdown zone
// (straight in) or the field (circling).
struct LineValue {
  int altitude = 0;  // 0 none, -1 not authorized.
  char visibility[16] = "";
  int height = -1;
};
inline LineValue lineValue(const Airport& a, const Approach& p, const Minimum& m, unsigned cat) {
  LineValue v;
  v.altitude = m.altitude[cat];
  formatVisibility(v.visibility, sizeof(v.visibility), m.visibility[cat]);
  bool circling = strstr(a.text(m.label), "CIRCL") != nullptr;
  float base = circling ? a.entry().elevationFt : approachFieldFt(a, p);
  if (v.altitude > 0 && isfinite(base)) v.height = int(lroundf(v.altitude - base));
  return v;
}

// The frequencies to brief, from the plate's strip, else the airport's: weather first, then approach, the
// tower or the common frequency, ground.
struct Comm {
  const char* name;
  uint16_t khz, khz2;
  uint8_t kind, flags;
};
inline unsigned comms(const Airport& a, const Approach& p, Comm* out, unsigned capacity, bool everything) {
  unsigned n = 0;
  auto from = [&](const Frequency* list, unsigned count) {
    for (unsigned i = 0; i < count && n < capacity; i++)
      if (list[i].khz) out[n++] = Comm{a.text(list[i].name), list[i].khz, list[i].khz2, list[i].kind, list[i].flags};
  };
  if (everything) {
    from(a.comms, a.block->comms);
    if (!n) from(a.frequencies + p.frequencyFirst, p.frequencyCount);
    return n;
  }
  Comm all[24];
  unsigned count = 0;
  for (unsigned i = 0; i < p.frequencyCount && count < 24; i++) {
    const Frequency& f = a.frequencies[p.frequencyFirst + i];
    if (f.khz) all[count++] = Comm{a.text(f.name), f.khz, f.khz2, f.kind, f.flags};
  }
  for (unsigned i = 0; i < a.block->comms && count < 24; i++) {  // What the plate's strip did not give.
    const Frequency& f = a.comms[i];
    bool have = false;
    for (unsigned j = 0; j < count; j++) have |= all[j].kind == f.kind || all[j].khz == f.khz;
    if (f.khz && !have) all[count++] = Comm{a.text(f.name), f.khz, f.khz2, f.kind, f.flags};
  }
  static const uint8_t order[] = {Atis, Weather, ApproachControl, Tower, Ctaf, Ground, Unicom, Clearance, Radio};
  for (uint8_t kind : order)
    for (unsigned j = 0; j < count && n < capacity; j++)
      if (all[j].kind == kind && !(kind == Weather && n && out[0].kind == Atis) && !(kind == Ctaf && n && out[n - 1].kind == Tower &&
                                                                                    out[n - 1].khz == all[j].khz)) {
        out[n++] = all[j];
        break;
      }
  return n;
}

// The final approach fix: the leg with that role, or the first of the final with an altitude.
inline const Leg* finalFix(const Airport& a, const Approach& p) {
  for (unsigned i = 0; i < p.finalCount; i++)
    if (a.legs[p.finalFirst + i].roles & FinalFix) return &a.legs[p.finalFirst + i];
  return nullptr;
}
inline float nmBetween(float lat0, float lon0, float lat1, float lon1) {
  return float(directLeg(lat0, lon0, lat1, lon1).nauticalMiles);
}

// ---- The profile ------------------------------------------------------------------------------------------
struct ProfileFix {
  char fix[7];
  float nm;  // To the end of the final: the missed approach point.
  int16_t alt1, alt2;
  uint8_t kind, roles;
};
constexpr unsigned profileCapacity = 12;
// The final's fixes, each with its distance to the missed approach point along the legs.
inline unsigned profileOf(const Airport& a, const Approach& p, ProfileFix* out) {
  unsigned n = 0;
  const Leg* previous = nullptr;
  float run[profileCapacity];
  for (unsigned i = 0; i < p.finalCount && n < profileCapacity; i++) {
    const Leg& l = a.legs[p.finalFirst + i];
    if (!isfinite(l.latitude)) continue;
    ProfileFix f{};
    name<6>(f.fix, l.fix);
    f.alt1 = l.altitude1;
    f.alt2 = l.altitude2;
    f.kind = l.altitudeKind;
    f.roles = l.roles;
    float seg = 0;
    if (previous) seg = l.length10 && l.pathTerm != IF ? l.length10 / 10.f : nmBetween(previous->latitude, previous->longitude, l.latitude, l.longitude);
    run[n] = seg;
    out[n++] = f;
    previous = &l;
  }
  if (!n) return 0;
  out[n - 1].nm = 0;
  for (int i = int(n) - 2; i >= 0; i--) out[i].nm = out[i + 1].nm + run[i + 1];
  return n;
}
inline void dashed(int x0, int x1, int y, uint16_t c, unsigned a = opaque) {
  for (int x = x0; x < x1; x += dp(9)) fill(x, y, x + dp(5) < x1 ? dp(5) : x1 - x, 1, c, a);
}
inline void dashedLine(float x0, float y0, float x1, float y1, float w, uint16_t c) {
  float len = hypotf(x1 - x0, y1 - y0);
  for (float t = 0; t < len; t += dp(10)) {
    float e = fminf(t + dp(6), len);
    stroke(x0 + (x1 - x0) * t / len, y0 + (y1 - y0) * t / len, x0 + (x1 - x0) * e / len, y0 + (y1 - y0) * e / len, w, c);
  }
}
}  // namespace brief

// ---- The rail ----------------------------------------------------------------------------------------------
inline void iconBrief(int x, int y, uint16_t c) {
  for (int i = 0; i < 3; i++) {
    circle(x - dp(8), y - dp(6) + i * dp(6), dp(1.4f), c);
    stroke(x - dp(4), y - dp(6) + i * dp(6), x + dp(9), y - dp(6) + i * dp(6), .8f, c);
  }
}
inline void iconLegs(int x, int y, uint16_t c) {
  stroke(x - dp(9), y + dp(6), x - 1, y - dp(4), .8f, c);
  stroke(x - 1, y - dp(4), x + dp(9), y + 2, .8f, c);
  for (float p : {-9.f, -1.f, 9.f}) circle(x + dp(p), p < -5 ? y + dp(6) : p < 5 ? y - dp(4) : y + 2, dp(2.4f), c, opaque, .8f);
}
inline void iconDescent(int x, int y, uint16_t c) {
  stroke(x - dp(11), y - dp(6), x - dp(4), y - dp(6), .9f, c);
  stroke(x - dp(4), y - dp(6), x + dp(9), y + dp(5), .9f, c);
  stroke(x - dp(12), y + dp(7), x + dp(12), y + dp(7), .7f, c);
}
inline void iconMinimums(int x, int y, uint16_t c) {
  stroke(x - dp(11), y + dp(3), x + dp(11), y + dp(3), .9f, c);
  stroke(x, y - dp(9), x, y - 1, .8f, c);
  stroke(x - dp(4), y - dp(5), x, y - 1, .8f, c);
  stroke(x + dp(4), y - dp(5), x, y - 1, .8f, c);
}
inline void iconMissed(int x, int y, uint16_t c) {
  stroke(x - dp(11), y + dp(7), x - 2, y - 2, .9f, c);
  arc(x + dp(3), y - 2, dp(5), 270, 360, .9f, c);
  stroke(x + dp(3), y - dp(7), x + dp(9), y - dp(7), .9f, c);
  stroke(x + dp(9), y - dp(7), x + dp(6), y - dp(10), .8f, c);
  stroke(x + dp(9), y - dp(7), x + dp(6), y - dp(4), .8f, c);
}
inline void iconRunway(int x, int y, uint16_t c) {
  stroke(x - dp(7), y + dp(9), x - dp(3), y - dp(9), .8f, c);
  stroke(x + dp(7), y + dp(9), x + dp(3), y - dp(9), .8f, c);
  for (int i = 0; i < 3; i++) stroke(x, y + dp(6) - i * dp(6), x, y + dp(3) - i * dp(6), .7f, c);
}

// The rail, as Settings': the tabs, divided by hairlines, and at its foot the keys that fly the approach
// (or, while it is flown, go around and stop it).
constexpr int railTabTop = headH + 1, railTabPitch = finger(44);
void approachRail(const approachpack::Airport& a, const approachpack::Approach& p, unsigned k) {
  ApproachPage& pg = approachPage;
  fill(0, railTabTop, slotW, H - railTabTop, rail);
  vline(slotW, railTabTop, H);
  static const char* const names[] = {"Brief", "Legs", "Profile", "Minimums", "Missed", "Airport"};
  for (int i = 0; i < approachDetailTabs; i++) {
    int y = railTabTop + i * railTabPitch, mid = y + railTabPitch / 2;
    bool active = i == pg.tab;
    rowGround(0, y, slotW, railTabPitch - 1, active);
    uint16_t c = active ? ice : dim;
    switch (i) {
      case BriefTab: iconBrief(dp(26), mid, c); break;
      case LegsTab: iconLegs(dp(26), mid, c); break;
      case ProfileTab: iconDescent(dp(26), mid, c); break;
      case MinimumsTab: iconMinimums(dp(26), mid, c); break;
      case MissedTab: iconMissed(dp(26), mid, c); break;
      default: iconRunway(dp(26), mid, c);
    }
    textMid(rowFigures, dp(50), mid, names[i], active ? ice : ink);
    target(0, y, slotW, railTabPitch, ApproachDetailTab, i);
  }
  bool isFlown = flown.flyer.active && flown.index == a.index && flown.approachIndex == int(k);
  constexpr int foot = H - dp(52), w = slotW + 1;
  if (isFlown) {
    key(0, foot - dp(51), w, dp(52), "Go around", ApproachGoAround, 0, flown.guide.missed ? Disabled : Plain);
    key(0, foot, w, dp(52), pg.confirmStop ? "Confirm stop" : "Stop approach", ApproachStop, 0, pg.confirmStop ? Danger : Plain);
  } else if (flyable(a, k)) {
    int choices = joinChoices(p);
    if (pg.from >= choices) pg.from = choices - 1;
    label(dp(16), foot - dp(52), "JOIN", faint);
    key(0, foot - dp(43), w, dp(44), joinName(a, p, pg.from), ApproachJoin, 0, choices > 1 ? Plain : Disabled, false, barWordsS);
    key(0, foot, w, dp(52), "Fly", ApproachFly, 0, Primary);
  } else {
    textMid(barWords, slotW / 2, H - dp(30), "No path to fly", faint, Centre);
  }
}

// The head: the approach's name, its airport and the chart's edition, on every tab; the key back to the
// airport's approaches, and Close in the corner as on every page. The name is magenta only while this
// approach is the one flown.
constexpr int approachBackW = dp(108), approachBackX = closeX - approachBackW;
void approachTitle(const approachpack::Airport& a, const approachpack::Approach& p) {
  char name[48];
  approachName(name, sizeof(name), a, p);
  constexpr int keyX = approachBackX, x = slotW + dp(16);
  bool isFlown = flown.flyer.active && flown.index == a.index && flown.approachIndex == approachPage.selected;
  miniFlight(0, 0, slotW, headH);
  vline(slotW, 0, headH);
  hline(0, W, headH);
  {
    Clip c(x, 2, keyX - x - dp(12), dp(24));
    text(k19, x, dp(22), name, isFlown ? navInk : ink);
  }
  {
    // The chart's edition is always whole; a long airport name gives way to it.
    const char* where = *a.name() ? a.name() : airportNameOf(a.entry().ident);
    const char* edition = a.text(p.amendment);
    char tail[48] = "";
    if (*edition) snprintf(tail, sizeof(tail), "  " DOT "  %s", edition);
    else if (p.flags & approachpack::FromCap) snprintf(tail, sizeof(tail), "  " DOT "  NAV CANADA");
    int room = keyX - x - dp(12) - textWidth(b13, tail);
    char whole[112];  // Longer than fmt holds: "King County International Airport - Boeing Field".
    snprintf(whole, sizeof(whole), "%s " DOT " %s", a.entry().ident, where);
    int end = textFit(b13, x, dp(40), room, whole, dim);
    text(b13, end, dp(40), tail, faint);
  }
  headKey(closeX, approachBackW, "", ApproachBack);
  const char* ident = a.entry().ident;
  int left = keyX + (approachBackW - dp(16) - textWidth(rowFigures, ident)) / 2;
  iconChevronLeft(left + dp(4), headH / 2, ink);
  textMid(rowFigures, left + dp(16), headH / 2, ident, ink);
  closeKey(CloseApproach);
}

// ---- Brief ---------------------------------------------------------------------------------------------
void briefTab(const approachpack::Airport& a, const approachpack::Approach& p) {
  using namespace approachpack;
  using namespace brief;
  const unsigned cat = approachCategory();
  // Navaid, course and path, minimums.
  pane(left, dp(64), width, dp(120));
  const int col = width / 3;
  for (int i = 1; i < 3; i++) fill(left + i * col, dp(80), 1, dp(88), white, 3);
  int x = left + dp(18);
  char ident[7];
  name<6>(ident, p.navIdent);
  bool localizer = p.type == Ils || p.type == Loc || p.type == LocBackCourse || p.type == Lda || p.type == Sdf;
  if (p.navFrequency && *ident) {
    bool ndb = p.navFrequency & 0x8000;
    label(x, dp(86), fmt("%s %s", localizer ? "LOC" : ndb ? "NDB" : typeName(p.type), ident));
    int end = text(k29, x, dp(122), ndb ? fmt("%u", unsigned(p.navFrequency & 0x7FFF))
                                    : fmt("%u.%02u", unsigned(p.navFrequency / 100), unsigned(p.navFrequency % 100)), ink);
    if (ndb) text(barWords, end + dp(6), dp(122), "kHz", dim);
    Clip c(x, dp(132), col - dp(30), dp(22));
    morse(x, dp(148), ident, ice);
  } else if (p.type == Rnav || p.type == Gps || p.type == RnavRnp) {
    if (p.flags & NeedsAuthorization)  // RNP AR: the crew's authorization, said where the navaid would be.
      label(x, dp(86), p.type == RnavRnp ? "RNP AR " DOT " AUTHORIZATION" : "AUTHORIZATION REQUIRED", gold);
    else
      label(x, dp(86), p.waasChannel ? "RNAV " DOT " WAAS CHANNEL" : p.type == RnavRnp ? "RNAV " DOT " RNP" : "RNAV");
    text(k29, x, dp(122), p.waasChannel ? fmt("%05lu", (unsigned long)p.waasChannel) : "GPS", ink);
    const char* id = a.text(p.approachId);
    if (*id) text(rowFigures, x, dp(148), id, ink);
    char lines[64];
    lineNames(lines, sizeof(lines), a, p);
    Clip c(x, dp(156), col - dp(26), dp(22));
    text(barWords, x, dp(170), lines, dim);
  } else if (p.type == Visual) {  // Built from the runway (VisualApproach.h): the GPS's line to it.
    label(x, dp(86), "VISUAL " DOT " GPS PATH");
    text(k29, x, dp(122), "Runway", ink);
    text(barWords, x, dp(148), "Built from it, not published", gold);
  } else {
    label(x, dp(86), *typeName(p.type) ? typeName(p.type) : "APPROACH");
    text(k29, x, dp(122), "GPS", ink);
    text(barWords, x, dp(148), "No navaid read off the plate", faint);
  }
  x = left + col + dp(18);
  label(x, dp(86), "FINAL COURSE");
  text(k29, x, dp(122), p.finalCourse10 != noCourse ? fmt("%s" DEG, heading3(p.finalCourse10 / 10.f)) : DASH, ink);
  {
    const char* path = p.pathAngle100 ? fmt("%s %.2f" DEG "%s", p.type == Ils ? "GS" : flownVertically(p) ? "GP" : "VDA", p.pathAngle100 / 100.f,
                                            p.tchFt ? fmt(" " DOT " TCH %u", unsigned(p.tchFt)) : "")
                                      : ilsWithoutPath(p) ? "GS angle not read" : "No vertical path";
    text(rowFigures, x, dp(148), path, p.pathAngle100 ? ink : ilsWithoutPath(p) ? amber : dim);
    if (p.pathAngle100 && shown.gs) {
      float fpm = shown.gsKt * 6076.1f / 60 * tanf(p.pathAngle100 / 100.f * .0174533f);
      text(barWords, x, dp(170), fmt("%s fpm at %ld kt", thousands(lroundf(fpm / 10) * 10), lroundf(shown.gsKt)), gold);
    }
  }
  x = left + 2 * col + dp(18);
  {
    int end = label(x, dp(86), "MINIMUMS ");
    label(end, dp(86), fmt("CAT %c", 'A' + cat), gold);
  }
  approach::Minimums m = approach::chooseMinimums(a, p, cat, flownVertically(p));
  if (isfinite(m.altitudeFt)) {
    int end = text(b20, x, dp(122), m.decision ? "DA" : "MDA", dim);
    text(k29, end + dp(7), dp(122), thousands(lroundf(m.altitudeFt)), ink);
    const char* line = "";
    for (unsigned i = 0; i < p.minimumCount && !*line; i++) {  // Which line it is.
      const Minimum& l = a.minimums[p.minimumFirst + i];
      if (l.altitude[cat] == int16_t(lroundf(m.altitudeFt))) line = a.text(l.label);
    }
    bool circling = strstr(line, "CIRCL") != nullptr;
    char vis[16];
    formatVisibility(vis, sizeof(vis), m.visibility);
    float base = circling ? a.entry().elevationFt : approachFieldFt(a, p);
    const char* height = isfinite(base) ? fmt("%s %ld", circling ? "HAA" : "HAT", lroundf(m.altitudeFt - base)) : "";
    text(rowFigures, x, dp(148), fmt("%s%s%s%s", height, *height && *vis ? " " DOT " " : "", vis, *vis && !strstr(vis, "RVR") ? " SM" : ""), ink);
    Clip c(x, dp(156), col - dp(26), dp(22));
    if (ilsWithoutPath(p) && !m.decision)
      text(barWords, x, dp(170), fmt("%s, not the ILS", line), amber);
    else
      text(barWords, x, dp(170), line, dim);
  } else {
    text(k29, x, dp(122), DASH, dim);
    if (p.type == Visual)
      text(barWords, x, dp(148), "None: the runway in sight", dim);
    else
      text(barWords, x, dp(148), p.flags & Briefed ? "None for this category" : "No plate on the card", amber);
  }

  // Final approach fix, touchdown zone, runway, safe altitude.
  pane(left, dp(190), width, dp(96));
  const int tile = width / 4;
  for (int i = 1; i < 4; i++) fill(left + i * tile, dp(204), 1, dp(68), white, 3);
  x = left + dp(18);
  if (const Leg* faf = finalFix(a, p)) {
    char fix[7];
    name<6>(fix, faf->fix);
    label(x, dp(212), fmt("%s %s", p.type == Ils || p.type == Gls ? "GS INTCP" : "FAF", fix));
    if (faf->altitude1 != noAltitude) marked(k22, x, dp(246), faf->altitude1, senseOf(faf->altitudeKind), ink);
    ProfileFix pf[profileCapacity];
    unsigned n = profileOf(a, p, pf);
    for (unsigned i = 0; i < n; i++)
      if (pf[i].roles & FinalFix) {
        text(barWords, x, dp(272), fmt("%.1f NM to the MAP", pf[i].nm), dim);
        break;
      }
  } else {
    label(x, dp(212), "FINAL APPROACH FIX");
    const char* fix = a.text(p.finalFix);
    text(rowFigures, x, dp(246), *fix ? fix : DASH, *fix ? ink : dim);
  }
  x = left + tile + dp(18);
  label(x, dp(212), "TDZE");
  float field = approachFieldFt(a, p);
  text(k22, x, dp(246), isfinite(field) ? thousands(lroundf(field)) : DASH, ink);
  text(barWords, x, dp(272), fmt("Field %s ft", thousands(a.entry().elevationFt)), dim);
  x = left + 2 * tile + dp(18);
  if (const Runway* r = runwayOf(a, p)) {
    label(x, dp(212), fmt("RWY %s", runwayName(*r)));
    // The landing distance where the chart or the airport data gives one shorter than the runway, and said so:
    // the Airport tab has the full length.
    unsigned length = p.landingFt ? p.landingFt : r->landingFt ? r->landingFt : r->lengthFt;
    int end = text(k22, x, dp(246), length ? thousands(length) : DASH, ink);
    if (length) text(barWords, end + dp(4), dp(246), r->lengthFt && length < r->lengthFt ? "ft LDA" : "ft", dim);
    const char* lights = a.text(p.approachLights);
    if (!*lights) lights = a.text(r->approachLights);
    const char* vgsi = a.text(r->vgsi);
    Clip c(x, dp(258), tile - dp(24), dp(22));
    text(barWords, x, dp(272), r->widthFt ? fmt("%u wide%s%s", unsigned(r->widthFt), *lights ? " " DOT " " : *vgsi ? " " DOT " " : "",
                                       *lights ? lights : vgsi)
                                 : *lights ? lights : vgsi, dim);
  } else {
    label(x, dp(212), "RUNWAY");
    text(k22, x, dp(246), "Circle", ink);
    text(barWords, x, dp(272), "No straight-in runway", dim);
  }
  x = left + 3 * tile + dp(14);
  if (a.block->msas) {
    const Msa& msa = a.msas[0];
    char centre[7];
    name<6>(centre, msa.center);
    label(x, dp(212), "MSA");
    text(barWordsS, x, dp(234), centre, dim);
    text(barWords, x, dp(254), fmt("%u NM", unsigned(msa.radiusNm)), faint);
    // The circle: sectors where the aircraft would be, north up; bearings on the chart are to the centre.
    const int cx = left + 4 * tile - dp(44), cy = dp(238), r = dp(34);
    circle(cx, cy, r, dim, opaque, .6f);
    unsigned sectors = msa.sectorCount > 4 ? 4 : msa.sectorCount;
    if (sectors <= 1) {
      textMid(barWordsS, cx, cy, thousands(msa.altitudeFt[0]), ink, Centre);
    } else {
      for (unsigned i = 0; i < sectors; i++) {
        float from = msa.from[i] + 180.f, to = msa.from[(i + 1) % sectors] + 180.f;
        stroke(cx, cy, cx + r * sinf(from * .0174533f), cy - r * cosf(from * .0174533f), .6f, dim);
        float span = fmodf(to - from + 720, 360), mid = (from + span / 2) * .0174533f;
        textMid(b12, cx + r * .58f * sinf(mid), cy - r * .58f * cosf(mid), fmt("%u", unsigned(msa.altitudeFt[i])), ink, Centre);
      }
    }
  } else {
    label(x, dp(212), "MSA");
    text(k22, x, dp(246), p.safeAltitudeFt ? thousands(p.safeAltitudeFt) : DASH, ink);
    text(barWords, x, dp(272), p.safeAltitudeFt ? "100 NM safe altitude" : "None given", dim);
  }

  // Frequencies.
  pane(left, dp(292), width, dp(60));
  Comm list[4];
  unsigned n = comms(a, p, list, 4, false);
  const int cell = width / 4;
  for (unsigned i = 0; i < n; i++) {
    int cx = left + dp(18) + int(i) * cell;
    if (i) fill(left + int(i) * cell, dp(304), 1, dp(36), white, 3);
    {
      // A long name loses the city first, then its end, to three dots: cut by the cell it broke off inside a letter.
      const int room = cell - dp(24);
      const char* whole = *list[i].name ? list[i].name : commLabel(list[i].kind);
      if (textWidth(b12, whole, 1.3f) > room) whole = commName(whole);
      char cut[64];
      snprintf(cut, sizeof(cut) - 3, "%s", whole);
      for (size_t n = strlen(cut); n && textWidth(b12, cut, 1.3f) > room;) {
        n--;
        while (n && (cut[n - 1] == ' ' || cut[n - 1] == ',')) n--;
        strcpy(cut + n, "...");
      }
      label(cx, dp(313), cut, list[i].kind == Atis ? ice : dim);
    }
    int end = text(b20, cx, dp(341), mhz(list[i].khz), ink);
    if (list[i].flags & 1 || list[i].kind == Ctaf) text(b12, end + dp(5), dp(341), "CTAF", faint);
  }
  if (!n) text(barWords, left + dp(18), dp(328), "No frequencies on file.", faint);

  // The missed approach.
  pane(left, dp(358), width, dp(114));
  label(left + dp(18), dp(380), "MISSED APPROACH", briefTold);
  const char* missed = a.text(p.missedText);
  if (p.climbFtPerNm) label(right - dp(18), dp(380), fmt("CLIMB %u FT/NM", unsigned(p.climbFtPerNm)), amber, Right);
  // With neither the plate's words nor coded steps the panel has no missed approach to show, and says so.
  const approach::Procedure* built = *missed || p.missedCount ? nullptr : builtFinal(a, unsigned(approachPage.selected));
  float climbTo = built ? missedAltitude(*built) : NAN;
  char climbs[128];  // Longer than fmt keeps.
  snprintf(climbs, sizeof(climbs), "Not read with certainty off the plate. The panel climbs straight ahead to %s; brief the rest from the chart.",
           isfinite(climbTo) ? thousands(lroundf(climbTo)) : "");
  wrapText(b15, left + dp(18), dp(403), width - dp(36), dp(21),
           *missed          ? missed
           : p.missedCount ? "Not read off the plate: see the Missed tab for the coded steps."
           : isfinite(climbTo)
               ? climbs
               : "Not read off the plate, and there are no coded steps. Brief it from the chart.",
           *missed ? ink : p.missedCount ? dim : amber, 3);
}

// ---- Legs ----------------------------------------------------------------------------------------------
// The rows the legs table shows: section headings and legs, for the chosen way in.
struct LegRow {
  int16_t leg;  // -1 a heading.
  uint8_t section;  // 0 the way in, 1 the final, 2 the missed approach, 3 fixes before the final not placed.
};
unsigned legRows(const approachpack::Airport& a, const approachpack::Approach& p, LegRow* out, unsigned capacity) {
  unsigned n = 0;
  auto add = [&](int16_t leg, uint8_t section) {
    if (n < capacity) out[n++] = LegRow{leg, section};
  };
  int transitions = p.flags & approachpack::Coded ? p.transitionCount : 0;
  int from = approachPage.from;
  if (from < transitions) {
    const approachpack::Transition& t = a.transitions[p.transitionFirst + from];
    add(-1, 0);
    for (unsigned i = 0; i < t.legCount; i++) add(int16_t(t.legFirst + i), 0);
  }
  // The plate's fixes before the final approach fix that could not be placed: by name and altitude, so the
  // pilot sees what the chart shows ahead of the final and that the panel does not fly it.
  if (unsigned before = p.flags & approachpack::Coded ? approachpack::unplacedCount(p) : 0) {
    add(-1, 3);
    for (unsigned i = before; i > 0; i--) add(int16_t(p.finalFirst - i), 3);
  }
  add(-1, 1);
  for (unsigned i = 0; i < p.finalCount; i++) add(int16_t(p.finalFirst + i), 1);
  if (p.missedCount) {
    add(-1, 2);
    for (unsigned i = 0; i < p.missedCount; i++) add(int16_t(p.finalFirst + p.finalCount + i), 2);
  }
  return n;
}
constexpr int legsTop = dp(104), legsRowsPerPage = wide ? 11 : 10, legsPitch = wide ? 41 : 34;
constexpr int legsCourseX = dp(440), legsDistX = dp(500), legsAltX = dp(596), legsNoteX = dp(614);  // The note keeps its room beside the page keys.
void legsHeader(int edge) {
  using namespace brief;
  label(left + dp(18), dp(88), "FIX", faint);
  label(legsCourseX, dp(88), "COURSE", faint, Right);
  label(legsDistX, dp(88), "NM", faint, Right);
  label(legsAltX, dp(88), "ALTITUDE", faint, Right);
  label(legsNoteX, dp(88), "NOTE", faint);
  rule(left + dp(12), edge, dp(96));
}
inline void roleChip(int x, int y, uint8_t roles) {
  const char* tag = brief::roleTag(roles);
  if (!*tag) return;
  int w = textWidth(b12, tag, 1.3f) + dp(10);
  fill(x + dp(8), y + dp(9), w, dp(18), roles & approachpack::FinalFix ? selectedFill : rgb(0x1A222C));
  label(x + dp(13), y + dp(22), tag, roles & approachpack::FinalFix ? ice : dim);
}
// An approach packed without a path: a Canadian one whose fixes were not all placed, or a US plate CIFP does
// not code. No legs, and exactly what is missing, as the pack recorded it. The Brief and Minimums tabs still
// hold what was read.
void notFlown(const approachpack::Airport& a, const approachpack::Approach& p, const char* tab) {
  using namespace brief;
  label(left + dp(18), dp(92), tab, dim);
  text(b15, left + dp(18), dp(124), p.runway < 0 ? "A circling approach: no final to fly." : "No path to fly.", ink);
  const char* missing = a.text(p.missing);
  wrapText(barWords, left + dp(18), dp(152), width - dp(36), dp(19),
           *missing ? missing : "The plate's fixes could not be placed. Fly it as the chart shows, or with vectors from ATC.",
           dim, 12);
}
void legsTab(const approachpack::Airport& a, const approachpack::Approach& p) {
  using namespace approachpack;
  using namespace brief;
  ApproachPage& pg = approachPage;
  pane(left, dp(64), width, dp(408));
  if (!(p.flags & Coded)) {
    notFlown(a, p, "LEGS");
    return;
  }
  LegRow rows[160];
  unsigned count = legRows(a, p, rows, 160);
  int pages = int((count + legsRowsPerPage - 1) / legsRowsPerPage);
  // The page keys at the table's right edge, as on every list; the rows give them room.
  constexpr int pagerX = W - pagerW;
  int edge = pages > 1 ? pagerX : right;
  if (pg.legsPage >= pages) pg.legsPage = pages - 1;
  if (pg.legsPage < 0) pg.legsPage = 0;
  legsHeader(edge);
  constexpr int courseX = legsCourseX, distX = legsDistX, altX = legsAltX, noteX = legsNoteX;
  const float variation = airportVariation(a);
  for (int r = 0; r < legsRowsPerPage; r++) {
    unsigned i = unsigned(pg.legsPage * legsRowsPerPage + r);
    if (i >= count) break;
    int y = legsTop + r * legsPitch;
    const LegRow& row = rows[i];
    if (row.leg < 0) {
      const char* heading = row.section == 1 ? "FINAL" : row.section == 2 ? "MISSED APPROACH" : row.section == 3 ? "BEFORE THE FINAL" : joinName(a, p, pg.from);
      label(left + dp(18), y + dp(22), row.section == 0 ? fmt("WAY IN " DOT " %s", heading) : heading, row.section == 2 ? briefTold : row.section == 3 ? dim : ice);
      continue;
    }
    const Leg& l = a.legs[row.leg];
    uint16_t c = row.section == 2 && !wide ? amber : row.section == 3 ? dim : ink;
    char fix[7];
    name<6>(fix, l.fix);
    const char* action = legAction(l);
    int end;
    if (*action || !*fix) {
      end = text(rowFigures, left + dp(18), y + dp(22), *action ? action : "Point", c);
    } else {
      end = text(k19, left + dp(18), y + dp(23), fix, c);
    }
    roleChip(end, y, l.roles);
    // A leg from the fix before, track to fix or direct: its course and length worked out from the two fixes
    // where the coded leg gives none.
    const Leg* before = nullptr;
    for (int j = int(i) - 1; j >= 0 && !before; j--)
      if (rows[j].leg >= 0) before = &a.legs[rows[j].leg];
    bool between = before && isfinite(before->latitude) && isfinite(l.latitude) && (l.pathTerm == TF || l.pathTerm == DF || l.pathTerm == CF);
    DirectLeg d = between ? directLeg(before->latitude, before->longitude, l.latitude, l.longitude) : DirectLeg{0, NAN};
    float course = l.course10 >= 0 ? l.course10 / 10.f : between && d.nauticalMiles > .05 ? float(d.trueBearing) - variation : NAN;
    if (isfinite(course)) text(rowFigures, courseX, y + dp(22), fmt("%s" DEG, heading3(fmodf(course + 360, 360))), ink, Right);
    bool hold = l.pathTerm == HM || l.pathTerm == HA || l.pathTerm == HF;
    float nm = l.length10 && !hold ? l.length10 / 10.f : between && d.nauticalMiles > .05 ? float(d.nauticalMiles) : NAN;
    if (isfinite(nm)) text(rowFigures, distX, y + dp(22), fmt("%.1f", nm), ink, Right);
    legAltitude(rowFigures, altX, y + dp(22), l, c);
    char note[48];
    // Ahead of the final as flown: not placed, or placed with the fix after it not, so not joined through.
    if (row.section == 3) snprintf(note, sizeof(note), isfinite(l.latitude) ? "Not flown" : "Not placed");
    else legNote(note, sizeof(note), l);
    {
      Clip clip(noteX - dp(4), y, edge - noteX + dp(4), legsPitch);
      text(barWords, noteX, y + dp(22), note, dim);
    }
    rule(left + dp(12), edge, y + legsPitch - 1, 2);
  }
  listPager(pagerX, headH, H, pg.legsPage, unsigned(pages), ApproachLegsPage);
}

// ---- Profile -------------------------------------------------------------------------------------------
void profileTab(const approachpack::Airport& a, const approachpack::Approach& p) {
  using namespace approachpack;
  using namespace brief;
  pane(left, dp(64), width, dp(282));
  ProfileFix fixes[profileCapacity];
  unsigned n = p.flags & Coded ? profileOf(a, p, fixes) : 0;
  const unsigned cat = approachCategory();
  approach::Minimums mins = approach::chooseMinimums(a, p, cat, flownVertically(p));
  const Runway* rw = runwayOf(a, p);
  float field = approachFieldFt(a, p);
  float threshold = rw ? rw->thresholdFt : field;
  float crossing = threshold + (p.tchFt ? p.tchFt : rw && rw->tchFt ? rw->tchFt : 50);
  float slope = p.pathAngle100 ? tanf(p.pathAngle100 / 100.f * .0174533f) * 6076.1f : 0;  // ft per NM.
  const approach::Procedure* built = p.flags & Coded ? builtFinal(a, unsigned(approachPage.selected)) : nullptr;
  bool advisory = false;
  bool vertical = flownVertically(p) && slope > 0;
  if (!(p.flags & Coded)) {
    notFlown(a, p, "PROFILE");
  } else if (n < 2) {
    label(left + dp(18), dp(92), "PROFILE", dim);
    text(b15, left + dp(18), dp(124), p.runway < 0 ? "A circling approach: no final to draw." : "No final to draw.", dim);
    text(barWords, left + dp(18), dp(148), "The coded legs give fewer than two fixes on the final.", faint);
  } else {
    const int L = left + dp(40), R = right - dp(112), T = dp(136), G = dp(300);
    float farNm = fixes[0].nm * 1.04f + .3f;
    float top = -1e9f, low = isfinite(threshold) ? threshold : 0;
    for (unsigned i = 0; i < n; i++)
      if (fixes[i].alt1 != noAltitude) top = fmaxf(top, fixes[i].alt1);
    if (top < low + 500) top = low + 1500;
    top += (top - low) * .12f;
    low -= (top - low) * .08f;
    auto X = [&](float nm) { return R - nm / farNm * (R - L); };
    auto Y = [&](float ft) { return G - (ft - low) / (top - low) * (G - T); };
    // Ground at the touchdown zone, and the runway.
    float gy = Y(isfinite(threshold) ? threshold : low);
    fill(L - dp(20), int(gy), right - dp(12) - (L - dp(20)), G + dp(34) - int(gy), rgb(0x10171F));
    span(L - dp(20), right - dp(12), int(gy), white, 6);
    fill(int(X(0)), int(gy) - 2, dp(36), dp(4), ink);
    // Where each fix is: its name over a dashed line, its distance under the ground.
    for (unsigned i = 0; i < n; i++) {
      const ProfileFix& f = fixes[i];
      int x = int(X(f.nm));
      for (int y = dp(108); y < int(gy); y += dp(8)) fill(x, y, 1, dp(4), white, 6);
      bool faf = f.roles & FinalFix, map = f.roles & MissedPoint;
      textMid(barWordsS, x, dp(84), f.fix, faf ? ice : ink, Centre);
      if (faf || map) label(x, dp(104), faf ? "FAF" : "MAP", faf ? ice : dim, Centre);
      text(b12, x, int(gy) + dp(18), fmt("%.1f", f.nm), faint, Centre);
    }
    // The distances between fixes, along the ground.
    for (unsigned i = 0; i + 1 < n; i++) {
      float d = fixes[i].nm - fixes[i + 1].nm;
      if (X(fixes[i + 1].nm) - X(fixes[i].nm) > dp(44)) text(barWords, int((X(fixes[i].nm) + X(fixes[i + 1].nm)) / 2), int(gy) + dp(36),
                                                          fmt("%.1f NM", d), dim, Centre);
    }
    // The path: level to the final approach fix, then down the glidepath, or step by step to the minimums.
    float px = X(fixes[0].nm), py = Y(fixes[0].alt1 != noAltitude ? fixes[0].alt1 : top);
    int fafIndex = -1;
    for (unsigned i = 0; i < n; i++)
      if (fixes[i].roles & FinalFix) fafIndex = int(i);
    for (unsigned i = 1; i < n; i++) {
      const ProfileFix& f = fixes[i];
      if (vertical && int(i) > fafIndex && fafIndex >= 0) break;
      float alt = f.alt1 != noAltitude && !(f.roles & MissedPoint) ? f.alt1 : NAN;
      if (!isfinite(alt)) break;
      float x = X(f.nm), y = Y(alt);
      if (y > py + .5f) {
        float cut = fminf(X(fixes[i - 1].nm) + dp(26), x);  // Descend as the previous fix is passed.
        stroke(px, py, cut, y, 1.4f, navInk);
        stroke(cut, y, x, y, 1.4f, navInk);
      } else {
        stroke(px, py, x, y, 1.4f, navInk);
      }
      px = x;
      py = y;
    }
    float floorFt = isfinite(mins.altitudeFt) ? mins.altitudeFt : NAN;
    if (vertical) {
      // From where the path meets the altitude held, down to the threshold crossing height.
      float hold = (py - G) / -(G - T) * (top - low) + low;
      float meetNm = (hold - crossing) / slope;
      float mx = X(meetNm);
      if (mx > px) stroke(px, py, mx, py, 1.4f, navInk);
      stroke(fmaxf(mx, px), py, X(0), Y(crossing), 1.6f, navInk);
      if (isfinite(floorFt)) {
        float daNm = (floorFt - crossing) / slope;
        float dx = X(daNm), dy = Y(floorFt);
        dashed(int(L - dp(20)), int(dx), int(dy), briefTold);
        circle(dx, dy, dp(3.5f), briefTold);
        text(barWordsS, int(L - dp(16)), int(dy) - dp(6), fmt("DA %s", thousands(lroundf(floorFt))), briefTold);
      }
    } else if (isfinite(floorFt)) {
      float my = Y(floorFt);
      float mapX = X(0);
      float cut = fminf(px + dp(26), mapX);
      float hold = (py - G) / -(G - T) * (top - low) + low;
      if (slope > 0 && hold > floorFt && floorFt > crossing) {
        // What the panel flies: level to the descent path (the plate's angle, or the advisory 3 degrees), down
        // it to the MDA, and level there to the missed approach point. Drawn to scale, as the path to a DA is.
        float mx = fmaxf(X((hold - crossing) / slope), px);
        cut = fminf(fmaxf(X((floorFt - crossing) / slope), mx), mapX);
        if (mx > px) stroke(px, py, mx, py, 1.4f, navInk);
        stroke(mx, py, cut, my, 1.4f, navInk);
      } else {
        stroke(px, py, cut, my, 1.4f, navInk);  // No angle to draw: down as the fix is passed.
      }
      stroke(cut, my, mapX, my, 1.4f, navInk);
      dashed(int(L - dp(20)), int(cut), int(my), briefTold);
      text(barWordsS, int(L - dp(16)), int(my) - dp(6), fmt("MDA %s", thousands(lroundf(floorFt))), briefTold);
    }
    // Altitudes at the fixes, above the path.
    for (unsigned i = 0; i < n; i++) {
      const ProfileFix& f = fixes[i];
      if (f.alt1 == noAltitude || f.roles & MissedPoint) continue;
      int x = int(X(f.nm));
      Sense s = senseOf(f.kind);
      marked(rowFigures, x + (i == 0 ? dp(6) : 0), int(Y(f.alt1)) - dp(12), f.alt1, s == Between ? AtOrBelow : s, ink, i == 0 ? Left : Centre);
    }
    // The way out: a climb from the missed approach point, and what it climbs to.
    float startY = isfinite(floorFt) ? Y(floorFt) : Y(crossing);
    float x0 = X(0) + dp(6);
    dashedLine(x0, startY, right - dp(40), dp(120), 1.1f, briefTold);
    stroke(right - dp(40), dp(120), right - dp(48), dp(122), 1, briefTold);
    stroke(right - dp(40), dp(120), right - dp(44), dp(127), 1, briefTold);
    float climbTo = built ? missedAltitude(*built) : NAN;
    for (unsigned i = 0; i < p.missedCount; i++) {
      const Leg& l = a.legs[p.finalFirst + p.finalCount + i];
      if (l.altitude1 != noAltitude && !(l.altitude1 <= climbTo)) climbTo = l.altitude1;
    }
    if (isfinite(climbTo)) text(rowFigures, right - dp(30), dp(104), thousands(lroundf(climbTo)), briefTold, Right);
    label(right - dp(30), dp(84), "MISSED", briefTold, Right);
  }

  // Descent rate and time, by groundspeed.
  pane(left, dp(352), dp(330), dp(120));
  label(left + dp(18), dp(374), "GROUNDSPEED KT", faint);
  static const int speeds[] = {70, 90, 110, 130};
  float mapNm = p.fafToMap10 ? p.fafToMap10 / 10.f : NAN;
  if (!isfinite(mapNm))
    for (unsigned i = 0; i < n; i++)
      if (fixes[i].roles & FinalFix) mapNm = fixes[i].nm;
  for (int i = 0; i < 4; i++) text(rowFigures, left + dp(180) + i * (wide ? 56 : 42), dp(374), fmt("%d", speeds[i]), dim, Right);
  label(left + dp(18), dp(402), advisory ? "FPM " DOT " 3" DEG " ADVISORY" : slope > 0 ? "FPM" : "FPM " DOT " NO PATH", advisory ? amber : faint);
  label(left + dp(18), dp(428), "FAF TO MAP", faint);
  for (int i = 0; i < 4; i++) {
    if (slope > 0) text(rowFigures, left + dp(180) + i * (wide ? 56 : 42), dp(402), fmt("%ld", lroundf(speeds[i] * slope / 60 / 10) * 10), ink, Right);
    if (isfinite(mapNm)) {
      int s = int(lroundf(mapNm / speeds[i] * 3600));
      text(rowFigures, left + dp(180) + i * (wide ? 56 : 42), dp(428), fmt("%d:%02d", s / 60, s % 60), ink, Right);
    }
  }
  if (shown.gs && shown.gsKt > 20) {
    float gs = shown.gsKt;
    const char* now = slope > 0 && isfinite(mapNm)
                          ? fmt("Now %ld kt: %ld fpm " DOT " %d:%02d", lroundf(gs), lroundf(gs * slope / 60 / 10) * 10,
                                int(lroundf(mapNm / gs * 3600)) / 60, int(lroundf(mapNm / gs * 3600)) % 60)
                      : slope > 0 ? fmt("Now %ld kt: %ld fpm", lroundf(gs), lroundf(gs * slope / 60 / 10) * 10)
                      : isfinite(mapNm) ? fmt("Now %ld kt: %d:%02d to the MAP", lroundf(gs), int(lroundf(mapNm / gs * 3600)) / 60,
                                              int(lroundf(mapNm / gs * 3600)) % 60)
                                        : "";
    text(barWordsS, left + dp(18), dp(458), now, gold);
  } else if (isfinite(mapNm)) {
    text(barWords, left + dp(18), dp(458), fmt("FAF to MAP %.1f NM", mapNm), dim);
  }
  // The notes printed in the profile and the plan view.
  pane(left + dp(338), dp(352), width - dp(338), dp(120));
  label(left + dp(356), dp(374), "ON THE CHART", faint);
  const char* notes = a.text(p.chartNotes);
  if (!*notes) {
    text(barWords, left + dp(356), dp(400), "No notes in the profile or plan view.", faint);
  } else {
    int y = dp(398);
    char one[200];
    for (const char* s = notes; *s && y < dp(470);) {
      const char* bar = strstr(s, " | ");
      size_t len = bar ? size_t(bar - s) : strlen(s);
      snprintf(one, sizeof(one), "%.*s", int(len < sizeof(one) - 1 ? len : sizeof(one) - 1), s);
      int lines = wrapText(barWords, left + dp(356), y, width - dp(338) - dp(36), dp(17), one, ink, (dp(470) - y) / dp(17));
      y += lines * dp(17) + dp(4);
      s = bar ? bar + 3 : s + len;
    }
  }
}

// ---- Minimums ------------------------------------------------------------------------------------------
void minimumsTab(const approachpack::Airport& a, const approachpack::Approach& p) {
  using namespace approachpack;
  using namespace brief;
  const unsigned cat = approachCategory();
  unsigned lines = p.minimumCount > 6 ? 6 : p.minimumCount;
  int tableH = lines ? dp(48) + int(lines) * dp(44) : dp(80);
  pane(left, dp(64), width, tableH);
  const int col0 = left + dp(196), colW = (right - dp(12) - col0) / 4;
  // This aircraft's column, in gold.
  fill(col0 + int(cat) * colW + 2, headH + 1, colW - dp(4), dp(64) + tableH + dp(3) - headH - 1, gold, 3);
  fill(col0 + int(cat) * colW + 2, dp(64) + tableH, colW - dp(4), 2, gold);
  label(left + dp(18), dp(92), "LINE", faint);
  for (int c = 0; c < 4; c++)
    label(col0 + c * colW + colW / 2, dp(92), fmt("CAT %c", 'A' + c), c == int(cat) ? gold : faint, Centre);
  if (!lines) text(b15, left + dp(18), dp(130), p.flags & Briefed ? "No minimums read off the plate." : "No plate on the card: minimums unknown.", amber);
  for (unsigned i = 0; i < lines; i++) {
    const Minimum& m = a.minimums[p.minimumFirst + i];
    int y = dp(104) + int(i) * dp(44);
    rule(left + dp(12), right - dp(12), y, 2);
    {
      Clip c(left + dp(12), y + 2, col0 - left - dp(16), dp(42));
      text(rowFigures, left + dp(18), y + dp(22), a.text(m.label), ink);
      bool circling = strstr(a.text(m.label), "CIRCL") != nullptr;
      int end = label(left + dp(18), y + dp(38), m.kind ? "MDA" : "DA", dim);
      label(end + dp(6), y + dp(38), circling ? DOT " VIS " DOT " HAA" : DOT " VIS " DOT " HAT", faint);
    }
    for (unsigned c = 0; c < 4; c++) {
      LineValue v = lineValue(a, p, m, c);
      int cx = col0 + int(c) * colW + colW / 2;
      uint16_t ink2 = c == cat ? ink : dim;
      if (v.altitude < 0) {
        text(rowFigures, cx, y + dp(24), "NA", faint, Centre);
      } else if (v.altitude == 0) {
        text(rowFigures, cx, y + dp(24), DASH, faint, Centre);
      } else {
        text(c == cat ? b20 : rowFigures, cx, y + dp(24), thousands(v.altitude), ink2, Centre);
        bool circling = strstr(a.text(m.label), "CIRCL") != nullptr;
        const char* vis = *v.visibility ? (strstr(v.visibility, "RVR") ? v.visibility : fmt("%s SM", v.visibility)) : "";
        (void)circling;
        text(wide ? b13s : b12, cx, y + dp(39), fmt("%s%s%s", vis, v.height >= 0 && *vis ? " " DOT " " : "", v.height >= 0 ? fmt("%d", v.height) : ""),
             c == cat ? dim : faint, Centre);
      }
    }
  }
  // What qualifies them.
  int top = dp(64) + tableH + dp(8);
  pane(left, top, width, dp(472) - top);
  int y = top + dp(24);
  char flags[120] = "";
  auto add = [&](const char* s) { snprintf(flags + strlen(flags), sizeof(flags) - strlen(flags), "%s%s", *flags ? "   " : "", s); };
  if (p.chartFlags & AlternateNa) add("Alternate NA");
  else if (p.chartFlags & AlternateNonstandard) add("Alternate minimums nonstandard");
  if (p.chartFlags & TakeoffNonstandard) add("Takeoff minimums nonstandard");
  if (p.coldTemperatureC != 127) add(fmt("Cold temperature airport %d" DEG "C", int(p.coldTemperatureC)));
  label(left + dp(18), y, "NOTES", faint);
  if (*flags) text(barWordsS, left + dp(90), y, flags, amber);
  const char* notes = a.text(p.notes);
  int room = (dp(472) - dp(12) - (y + dp(22))) / dp(18) + 1;
  if (room > 0) wrapText(b15, left + dp(18), y + dp(24), width - dp(36), dp(18), *notes ? notes : "None on the plate.", *notes ? ink : faint, room);
}

// ---- Missed --------------------------------------------------------------------------------------------
// The hold, north up: the inbound leg ending at the fix, the turns on the side the procedure says.
void drawHold(int cx, int cy, const approachpack::Leg& l) {
  using namespace brief;
  float course = l.course10 / 10.f * .0174533f;
  float ux = sinf(course), uy = -cosf(course);  // Inbound, on the screen.
  float side = l.roles & approachpack::TurnLeft ? -1.f : 1.f;
  float rx = -uy * side, ry = ux * side;  // Toward the outbound leg.
  const float len = dp(92.f), r = dp(26.f);
  float fx = cx + ux * len / 2 - rx * r, fy = cy + uy * len / 2 - ry * r;  // The fix.
  float ax = fx - ux * len, ay = fy - uy * len;
  auto bearing = [](float x, float y) { return atan2f(x, -y) * 57.29578f; };
  stroke(ax, ay, fx, fy, 1.6f, briefTold);
  stroke(ax + 2 * r * rx, ay + 2 * r * ry, fx + 2 * r * rx, fy + 2 * r * ry, 1.1f, briefTold);
  float a1 = bearing(ux, uy);
  arc(fx + rx * r, fy + ry * r, r, a1 - 90, a1 + 90, 1.1f, briefTold);
  arc(ax + rx * r, ay + ry * r, r, a1 + 90, a1 + 270, 1.1f, briefTold);
  // An arrow on the inbound leg, and the fix.
  float mx = (ax + fx) / 2, my = (ay + fy) / 2;
  stroke(mx, my, mx - ux * dp(7) + rx * dp(5), my - uy * dp(7) + ry * dp(5), 1.1f, briefTold);
  stroke(mx, my, mx - ux * dp(7) - rx * dp(5), my - uy * dp(7) - ry * dp(5), 1.1f, briefTold);
  const float tri[] = {fx, fy - dp(6), fx + dp(5.5f), fy + dp(4), fx - dp(5.5f), fy + dp(4)};
  polygon(tri, 3, ink);
}
void missedTab(const approachpack::Airport& a, const approachpack::Approach& p) {
  using namespace approachpack;
  using namespace brief;
  pane(left, dp(64), width, dp(136));
  label(left + dp(18), dp(88), "MISSED APPROACH", briefTold);
  if (p.climbFtPerNm) label(right - dp(18), dp(88), fmt("CLIMB %u FT/NM", unsigned(p.climbFtPerNm)), amber, Right);
  const char* missed = a.text(p.missedText);
  wrapText(b20, left + dp(18), dp(116), width - dp(36), dp(26),
           *missed          ? missed
           : p.missedCount ? "Not read off the plate. Fly the coded steps below."
                           : "Not read off the plate. Brief the missed approach from the chart.",
           *missed ? ink : p.missedCount ? dim : amber, 3);
  pane(left, dp(208), width, dp(264));
  label(left + dp(18), dp(230), "STEP BY STEP", faint);
  const Leg* hold = nullptr;
  int y = dp(258);
  for (unsigned i = 0; i < p.missedCount && y < dp(462); i++) {
    const Leg& l = a.legs[p.finalFirst + p.finalCount + i];
    if (l.pathTerm == HM || l.pathTerm == HA || l.pathTerm == HF) hold = &l;
    char fix[7];
    name<6>(fix, l.fix);
    const char* action = legAction(l);
    text(b15, left + dp(18), y, fmt("%u", i + 1), faint);
    int end = text(rowFigures, left + dp(40), y,
                   *action ? action
                   : hold == &l ? fmt("Hold at %s", fix)
                   : *fix ? (l.pathTerm == DF ? fmt("Direct %s", fix) : fmt("To %s", fix)) : "Point", ink);
    char words[48] = "";
    if (l.course10 >= 0) snprintf(words, sizeof(words), "%s" DEG, heading3(l.course10 / 10.f));
    if (*words) end = text(rowFigures, end + dp(10), y, words, dim);
    if (l.altitude1 != noAltitude) {
      Sense s = senseOf(l.altitudeKind);
      end = text(barWords, end + dp(12), y, s == AtOrAbove ? "at or above" : s == AtOrBelow ? "at or below" : "at", dim);
      marked(rowFigures, end + dp(6), y, l.altitude1, s == Between ? AtOrBelow : s, ink);
    }
    char note[48];
    legNote(note, sizeof(note), l);
    if (*note) text(barWords, left + dp(40), y + dp(17), note, dim);
    y += *note ? dp(40) : dp(30);
  }
  if (!p.missedCount)
    wrapText(b15, left + dp(18), dp(258), width - dp(36), dp(21),
             !(p.flags & Coded) && *a.text(p.missing) ? a.text(p.missing)
             : *missed                                ? "No coded steps: fly the words above."
                                                      : "No coded steps for this approach.",
             dim, 5);
  if (hold) {
    const int cx = right - dp(110), cy = dp(330);
    fill(right - dp(222), dp(222), 1, dp(236), white, 3);
    drawHold(cx, cy, *hold);
    char fix[7];
    name<6>(fix, hold->fix);
    text(rowFigures, right - dp(206), dp(244), fix, ink);
    text(barWords, right - dp(206), dp(262), fmt("%s" DEG " inbound " DOT " %s", heading3(hold->course10 / 10.f), hold->roles & TurnLeft ? "left" : "right"),
         dim);
    if (hold->length10) text(barWords, right - dp(206), dp(448), timedHold(*hold) ? fmt("%g minute legs", hold->length10 / 10.f)
                                                                       : fmt("%g NM legs", hold->length10 / 10.f), dim);
    if (hold->altitude1 != noAltitude) marked(rowFigures, right - dp(18), dp(448), hold->altitude1, senseOf(hold->altitudeKind), ink, Right);
  }
}

// ---- Airport -------------------------------------------------------------------------------------------
void airportTab(const approachpack::Airport& a, const approachpack::Approach& p) {
  using namespace approachpack;
  using namespace brief;
  const PackAirport& e = a.entry();
  pane(left, dp(64), dp(352), dp(408));
  label(left + dp(18), dp(88), "RUNWAYS", faint);
  text(barWords, left + dp(334), dp(88), fmt("Field %s ft", thousands(e.elevationFt)), dim, Right);
  // The approach's runway first, then the others: as many as fit.
  int y = dp(104);
  int order[24], count = 0;
  if (p.runway >= 0) order[count++] = p.runway;
  for (int i = 0; i < int(a.block->runways) && count < 24; i++)
    if (i != p.runway) order[count++] = i;
  for (int k = 0; k < count && y + dp(70) <= dp(468); k++) {
    const Runway& r = a.runways[order[k]];
    bool mine = order[k] == p.runway;
    if (k) rule(left + dp(12), left + dp(340), y - dp(4), 2);
    text(k19, left + dp(18), y + dp(20), runwayName(r), mine ? ice : ink);
    const char* size = r.lengthFt ? (r.widthFt ? fmt("%s " "\xC3\x97" " %u ft", thousands(r.lengthFt), unsigned(r.widthFt))
                                               : fmt("%s ft", thousands(r.lengthFt)))
                                  : "";
    {
      Clip c(left + dp(64), y, dp(276), dp(26));
      text(rowFigures, left + dp(64), y + dp(20), fmt("%s%s%s", size, *size && r.surface ? "  " : "", surfaceName(r.surface)), ink);
    }
    char lights[48];
    lightsWords(lights, sizeof(lights), r.lights);
    const char* als = a.text(r.approachLights);
    const char* vgsi = a.text(r.vgsi);
    char line[96];
    char landing[20] = "";
    if (r.landingFt && r.landingFt < r.lengthFt) snprintf(landing, sizeof(landing), "LDA %s  ", thousands(r.landingFt));
    snprintf(line, sizeof(line), "%s%s%s%s%s%s", landing, r.tdzeFt != -32768 ? fmt("TDZE %d", int(r.tdzeFt)) : "",
             *als ? "  " : "", als, *vgsi ? "  " : "", *vgsi ? (r.vgsiAngle100 ? fmt("%s %.2f" DEG, vgsi, r.vgsiAngle100 / 100.f) : vgsi) : "");
    {
      Clip c(left + dp(18), y + dp(26), dp(322), dp(40));
      text(barWords, left + dp(18), y + dp(42), line, dim);
      text(barWords, left + dp(18), y + dp(60), *lights ? lights : "Lights unknown", *lights ? dim : faint);
    }
    y += dp(74);
  }
  pane(left + dp(360), dp(64), width - dp(360), dp(408));
  label(left + dp(378), dp(88), "FREQUENCIES", faint);
  Comm list[14];
  unsigned n = comms(a, p, list, 14, true);
  for (unsigned i = 0; i < n; i++) {
    int ry = dp(116) + int(i) * dp(25);
    if (ry > dp(462)) break;
    // The frequency is whole; a long name gives way to it.
    char both[24];
    snprintf(both, sizeof(both), "%s", list[i].khz2 ? fmt("%s  %s", mhz(list[i].khz), mhz(list[i].khz2)) : mhz(list[i].khz));
    textFit(barWords, left + dp(378), ry, right - dp(18) - textWidth(rowFigures, both) - dp(14) - (left + dp(378)),
            *list[i].name ? commName(list[i].name) : commLabel(list[i].kind), list[i].kind == Atis ? ice : dim);
    text(rowFigures, right - dp(18), ry, both, ink, Right);
  }
  if (!n) text(barWords, left + dp(378), dp(116), "None on file.", faint);
}

void drawApproachDetail() {
  ApproachPage& pg = approachPage;
  const approachpack::Airport& a = browsed;
  if (pg.selected < 0 || pg.selected >= int(a.block->approaches)) {
    pg.view = AirportApproaches;
    return;
  }
  const approachpack::Approach& p = a.approaches[pg.selected];
  approachRail(a, p, unsigned(pg.selected));
  approachTitle(a, p);
  switch (pg.tab) {
    case LegsTab: legsTab(a, p); break;
    case ProfileTab: profileTab(a, p); break;
    case MinimumsTab: minimumsTab(a, p); break;
    case MissedTab: missedTab(a, p); break;
    case AirportTab: airportTab(a, p); break;
    default: briefTab(a, p);
  }
}
