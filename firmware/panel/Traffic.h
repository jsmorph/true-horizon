#pragma once
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

// Aircraft heard by the ADS-B receiver, an ADSBee 1421 on the cabin unit v2's header (CabinV2Board.h). It decodes by
// itself and sends each aircraft once a second in its CSBee format, plain text with a checksum (ADSBee m1421
// datasheet, 2026-12-14, section 4.2). This is the reading and the table; the wire is in TrafficFeed.h.
// Drawn by TrafficView.h and recorded by BlackboxFeed.h. Nothing here raises an alert or changes guidance.
namespace traffic {
struct Aircraft {
  uint32_t icao = 0, at = 0;  // `at`: when it was last heard, 0 an empty place.
  uint32_t placedAt = 0;      // When its position last moved: the receiver repeats the last one it has.
  char call[9] = "";
  bool airborne = false, placed = false, hasAltitude = false, hasTrack = false, hasSpeed = false, hasRate = false;
  double latitude = 0, longitude = 0;
  int altitudeFt = 0, trackDeg = 0, speedKt = 0, rateFpm = 0;  // The altitude is pressure altitude, as transponders send it.
  uint16_t squawk = 0;
  uint8_t category = 0, frames = 0;  // The emitter's category; good frames heard from it in the last second.
  int8_t signalDbm = 0;              // Of the last frame it was measured on; 0 for none yet.
  bool hasSquawk = false, hasGpsAltitude = false;
  int gpsAltitudeFt = 0;             // By its own GPS, which no altimeter setting or weather touches.
  uint32_t flags = 0;                // As the receiver gives them (Flag).
  uint16_t accuracy = 0;             // What it says of its position: the category (NACp) in bits 8 to 11.
  uint8_t version = 0;               // Of the ADS-B standard it sends by, 0 to 2.
  uint16_t lengthM = 0, widthM = 0;
  enum Flag : uint32_t { Military = 1u << 8, HeadingOnly = 1u << 14, Ident = 1u << 16, Resolution = 1u << 18 };
  // Its own estimate of how far out its position is, 95 % of the time, metres; 0 not given (RTCA DO-260B, NACp).
  int accuracyM() const {
    static constexpr int16_t metres[] = {0, 18520, 7408, 3704, 1852, 926, 556, 185, 93, 30, 10, 3, 0, 0, 0, 0};
    return metres[accuracy >> 8 & 15];
  }
  // As it is drawn, each let go only a little past where it began, so that nothing changes back and forth at its edge.
  int8_t trend = 0;               // Climbing 1, descending -1.
  bool near = false, level = true;
  bool apart = false;  // Seen well away from us in flight: not our own transponder, however near it comes later (OwnShip).
  // A threat (threatSeconds) once it has been one for a second, until it has not been for 4.
  bool alerted = false;
  bool told = false;  // NEARBY TRAFFIC or TRAFFIC has been up for it: once for each aircraft (NearbyTraffic, TrafficView.h).
  uint32_t threatSince = 0, threatAt = 0;
  void judged(bool threat, uint32_t ms) {
    if (threat) {
      if (!threatSince || ms - threatAt > 1500) threatSince = ms ? ms : 1;
      threatAt = ms;
      alerted |= ms - threatSince >= 1000;
    } else if (ms - threatAt >= 4000)
      alerted = false, threatSince = 0;
  }
  // For the log (BlackboxFeed.h): the report last written, and the name last written.
  uint32_t loggedAt = 0;
  uint32_t loggedName = 0;

  // Where it is by now: carried on from its last position along its track for a few seconds.
  void now(uint32_t ms, double& lat, double& lon) const {
    lat = latitude, lon = longitude;
    if (!airborne || !hasTrack || !hasSpeed || ms - placedAt > 20000) return;
    double nm = speedKt * ((ms - placedAt) / 3600000.0), angle = trackDeg * .017453292519943295;
    lat += nm * cos(angle) / 60;
    lon += nm * sin(angle) / 60 / fmax(.05, cos(latitude * .017453292519943295));
  }
};
struct Table {
  static constexpr int most = 64;
  static constexpr uint32_t staleMs = 15000;  // The receiver repeats an aircraft for 60 s after it was last heard.
  static constexpr uint32_t placeStaleMs = 25000;  // An airborne one whose position has not moved for this long is not drawn.
  Aircraft list[most];
  uint32_t reports = 0, badLines = 0, lineAt = 0;  // Lines with a good checksum; with a bad one; when the last good one came.
  uint32_t statsAt = 0, heard = 0, valid = 0;      // The receiver's own count of frames in its last second.

  bool live(const Aircraft& a, uint32_t now) const { return a.at && now - a.at < staleMs; }
  bool placed(const Aircraft& a, uint32_t now) const {
    return live(a, now) && a.placed && (!a.airborne || now - a.placedAt < placeStaleMs);
  }
  int count(uint32_t now) const {
    int n = 0;
    for (const Aircraft& a : list) n += live(a, now);
    return n;
  }
  // Nautical miles, near enough for a list.
  static float distanceNm(double lat0, double lon0, double lat1, double lon1) {
    double dy = (lat1 - lat0) * 60, dx = remainder(lon1 - lon0, 360) * 60 * cos((lat0 + lat1) * .5 * .017453292519943295);
    return float(hypot(dx, dy));
  }
  const Aircraft* nearest(double latitude, double longitude, uint32_t now, float& nm) const {
    const Aircraft* best = nullptr;
    for (const Aircraft& a : list) {
      if (!placed(a, now)) continue;
      float d = distanceNm(latitude, longitude, a.latitude, a.longitude);
      if (!best || d < nm) best = &a, nm = d;
    }
    return best;
  }
  void keep(Aircraft a) {
    Aircraft* place = &list[0];
    a.placedAt = a.at;
    for (Aircraft& b : list) {
      if (b.at && b.icao == a.icao) {
        place = &b;
        a.loggedAt = b.loggedAt, a.loggedName = b.loggedName;
        a.trend = b.trend, a.near = b.near, a.level = b.level, a.apart = b.apart, a.told = b.told;
        a.alerted = b.alerted, a.threatSince = b.threatSince, a.threatAt = b.threatAt;
        if (a.placed && b.placed && a.latitude == b.latitude && a.longitude == b.longitude) a.placedAt = b.placedAt;
        if (!a.frames) a.at = b.at;  // Repeated by the receiver, not heard again.
        break;
      }
      if (!b.at ? place->at != 0 : place->at && int32_t(b.at - place->at) < 0) place = &b;  // Else an empty place, or the oldest.
    }
    *place = a;
  }
};

// The kind of aircraft it says it is (the emitter categories of ADS-B, as the receiver numbers them).
inline const char* kindName(uint8_t category) {
  static const char* const names[] = {nullptr, "Light aircraft", "Small aircraft", "Large aircraft", "Large, strong wake", "Heavy aircraft",
                                      "High performance", "Helicopter", nullptr, "Glider", "Balloon or airship", "Parachutist", "Ultralight",
                                      nullptr, "Drone", "Spacecraft", nullptr, "Emergency vehicle", "Service vehicle", "Obstacle", "Obstacle", "Obstacle"};
  const char* name = category < sizeof(names) / sizeof(names[0]) ? names[category] : nullptr;
  return name ? name : "Type not given";
}
// What the three codes set aside for trouble say; nullptr for any other. `squawk` as sent, in octal.
inline const char* squawkMeaning(uint16_t squawk) {
  return squawk == 07500 ? "Hijack" : squawk == 07600 ? "Radio failure" : squawk == 07700 ? "Emergency" : nullptr;
}

// Our own aircraft, when it has a transponder that sends its position: the receiver hears it with all the others, and
// it would stand on top of us. Taken for ours once it has gone where we go for `holdMs`: within 150 m and 150 ft,
// within 10 degrees of our track and 10 kt of our speed. No other aircraft flies so, and it is ours until the panel is off.
// The limits are tight because what is taken for ours is no longer drawn nor alerted: an aircraft overtaking us slowly on
// our own track is the last one to hide. One seen 0.3 NM away in flight is never ours: our own never was.
struct OwnShip {
  static constexpr uint32_t holdMs = 30000;
  uint32_t icao = 0, candidate = 0, since = 0;
  void judge(const Aircraft& a, float nm, float relativeFt, float ourTrack, float ourKt, uint32_t now) {
    if (icao) return;
    bool with = !a.apart && a.airborne && nm < .08f && fabsf(relativeFt) < 150 && ourKt >= 40 && a.hasSpeed && fabsf(a.speedKt - ourKt) < 10 &&
                a.hasTrack && fabsf(remainderf(a.trackDeg - ourTrack, 360)) < 10;
    if (!with) {
      if (candidate == a.icao) candidate = 0;
      return;
    }
    if (candidate != a.icao) candidate = a.icao, since = now;
    else if (now - since >= holdMs) icao = a.icao;
  }
};

// Whether another aircraft comes too close: a traffic advisory, never a way to fly out of it.
//
// The limits are those of the traffic advisory systems (TSO-C147, as Garmin's guide to the GTS 800 series gives them,
// docs/systems/traffic.md): 30 s from it, or within 0.55 NM, and within 800 ft; near the ground 20 s, 0.2 NM and 600 ft.
// Those systems know only how far it is and how fast that shrinks. ADS-B says where it is going too, so one whose path
// passes wide of ours is left out: that part is ours, and provisional.
struct Encounter {
  float northNm, eastNm;    // Where it is from us.
  float northKt, eastKt;    // How it moves past us: its velocity less ours.
  float relativeFt = NAN;   // Its height less ours; NAN when either is not known.
  float relativeFpm = 0;    // Its climb less ours.
};
struct Limits {
  float seconds, nm, feet, passNm, blindSeconds;  // `blindSeconds`: for one that gives no height.
};
constexpr Limits highLimits{30, .55f, 800, 1, 20}, lowLimits{20, .2f, 600, .5f, 15};
constexpr float lowAglFt = 2000, lowKt = 120;  // Low at or under this height, or with no height, under this speed.
// The seconds until it is within the distance, 0 when it is already; NAN when it is no threat.
inline float threatSeconds(const Encounter& e, const Limits& l) {
  bool height = isfinite(e.relativeFt);
  float limit = height ? l.seconds : l.blindSeconds;
  float range2 = e.northNm * e.northNm + e.eastNm * e.eastNm, near2 = l.nm * l.nm, seconds = 0;
  if (range2 > near2) {
    float closing = -(e.northNm * e.northKt + e.eastNm * e.eastKt), speed2 = e.northKt * e.northKt + e.eastKt * e.eastKt;
    if (!(closing > 0)) return NAN;
    seconds = (range2 - near2) / closing * 3600;
    float pass2 = range2 - closing * closing / speed2;  // The closest it comes, both going on as they are.
    if (!(seconds < limit) || pass2 > l.passNm * l.passNm) return NAN;
  }
  if (height && fabsf(e.relativeFt) > l.feet) {
    float fpm = e.relativeFt > 0 ? -e.relativeFpm : e.relativeFpm;  // Positive: the heights are closing.
    if (!(fpm > 0) || !(fabsf(e.relativeFt) / fpm * 60 < limit)) return NAN;
  }
  return seconds;
}

// How near it comes, both going on as they are: the distance, and the seconds until then, 0 when it is going away
// already. False when neither moves against the other.
inline bool closest(const Encounter& e, float& nm, float& seconds) {
  float speed2 = e.northKt * e.northKt + e.eastKt * e.eastKt, along = -(e.northNm * e.northKt + e.eastNm * e.eastKt);
  if (!(speed2 > 25)) return false;  // 5 kt.
  float hours = along > 0 ? along / speed2 : 0;
  nm = hypotf(e.northNm + e.northKt * hours, e.eastNm + e.eastKt * hours);
  seconds = hours * 3600;
  return true;
}

inline uint16_t checksum(const char* p, size_t n) {
  uint16_t crc = 0xffff;
  while (n--) {
    uint8_t x = uint8_t(crc >> 8 ^ uint8_t(*p++));
    x ^= x >> 4;
    crc = uint16_t(crc << 8 ^ uint16_t(x << 12) ^ uint16_t(x << 5) ^ x);
  }
  return uint16_t(crc << 8 | crc >> 8);
}

struct Reader {
  static constexpr int longest = 320, mostFields = 24;
  char line[longest + 1];
  int length = 0;
  bool skipping = false;

  void reset() { length = 0, skipping = false; }
  // True at the end of a line whose checksum was good.
  bool receive(char c, Table& table, uint32_t now) {
    if (c == '\n' || c == '\r') {
      bool good = length && !skipping && take(table, now ? now : 1);
      reset();
      return good;
    }
    if (length < longest) line[length++] = c;
    else skipping = true;
    return false;
  }

 private:
  bool take(Table& table, uint32_t now) {
    line[length] = 0;
    if (line[0] != '#' || length < 8 || line[2] != ':') return false;  // An answer to a command, or something else.
    char* last = strrchr(line, ',');
    if (!last) return false;
    char* end = nullptr;
    unsigned long sum = strtoul(last + 1, &end, 16);
    // The datasheet does not say whether the comma before the checksum is in it.
    if (end == last + 1 || *end || (sum != checksum(line, size_t(last - line) + 1) && sum != checksum(line, size_t(last - line)))) {
      table.badLines++;
      return false;
    }
    *last = 0;
    char* field[mostFields] = {};
    int n = 0;
    for (char* p = line + 3; p && n < mostFields;) {
      field[n++] = p;
      if ((p = strchr(p, ','))) *p++ = 0;
    }
    table.lineAt = now;
    if (line[1] == 'S' && n >= 6) {
      // Every kind of frame: 56 bits, 112 bits.
      table.heard = strtoul(field[2], nullptr, 10) + strtoul(field[4], nullptr, 10);
      table.valid = strtoul(field[3], nullptr, 10) + strtoul(field[5], nullptr, 10);
      table.statsAt = now;
    }
    if (line[1] == 'A' && n >= 13) aircraft(field, n, table, now);
    return true;
  }
  static void aircraft(char* const* field, int count, Table& table, uint32_t now) {
    Aircraft a;
    a.icao = uint32_t(strtoul(field[0], nullptr, 16));
    if (!a.icao) return;
    uint32_t flags = uint32_t(strtoul(field[1], nullptr, 16));
    int n = 0;
    for (const char* p = field[2]; *p && n < 8; p++)
      if (*p > ' ' && *p < 127) a.call[n++] = *p;
    a.call[n] = 0;
    a.airborne = flags & 1;
    a.latitude = strtod(field[5], nullptr), a.longitude = strtod(field[6], nullptr);
    a.placed = flags & 8 && fabs(a.latitude) <= 90 && fabs(a.longitude) <= 180;
    a.hasAltitude = flags & 2, a.altitudeFt = atoi(field[7]);
    a.hasTrack = flags & 16 && !(flags & 1 << 14), a.trackDeg = atoi(field[9]);  // A heading, on the ground, is not a track.
    a.hasSpeed = flags & 32, a.speedKt = atoi(field[10]);
    a.hasRate = flags & 0xc0, a.rateFpm = atoi(field[flags & 64 ? 11 : 12]);
    a.flags = flags;
    a.hasGpsAltitude = flags & 4, a.gpsAltitudeFt = atoi(field[8]);
    a.hasSquawk = field[3][0] >= '0' && field[3][0] <= '7';  // "?" when it has not been heard.
    a.squawk = uint16_t(strtoul(field[3], nullptr, 8));
    a.category = uint8_t(atoi(field[4]));
    a.frames = 1;
    if (count >= 20) {
      uint32_t size = uint32_t(strtoul(field[14], nullptr, 16));
      a.accuracy = uint16_t(strtoul(field[13], nullptr, 16));
      a.widthM = size >> 2 & 127, a.lengthM = size >> 9 & 127;
      a.version = uint8_t(atoi(field[15]));
      a.signalDbm = int8_t(fmax(-127, fmin(0, atoi(field[16]))));
      a.frames = uint8_t(fmin(255, atoi(field[18]) + atoi(field[19])));
    }
    a.at = now;
    table.keep(a);
  }
};
}  // namespace traffic
