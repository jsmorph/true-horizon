#pragma once
#include <math.h>
#include <stdint.h>

// The speed the attitude filter works with when there is no airspeed: what the GPS and the turns flown can say of it.
//
// The filter takes the turn's push out of the accelerometer as yaw rate times speed, and the change of speed out of
// it too (Ahrs.h). Both are the air's: the push of a steady turn is the yaw rate times the TRUE AIRSPEED whatever the
// wind, and round a turn in a wind the groundspeed rises and falls while the airspeed does not. Given the groundspeed,
// as it was until 28 December 2026, a 30 degree turn in 30 kt of wind had the horizon up to 6 degrees out in bank and
// in pitch, with nothing to say so. The wind is found from the turns themselves (HeadingFusion): it is taken off the
// GPS's velocity by as much as it is known, against the wind there usually is.
//
// When the GPS goes, the last speed is held, and not how it was changing. Without one the filter takes a turn's push
// for gravity: a 20 degree turn read 5 degrees of bank less after 5 s and near level after a minute. An aircraft's
// speed is seldom a third off what it was; no speed is wholly wrong.
struct AttitudeSpeed {
  static constexpr float usualWindKt = 15;                // One standard deviation, each way.
  static constexpr uint32_t holdMs = 20 * 60000UL;        // As long as dead reckoning goes on (Position.h).
  struct Input {
    bool velocity = false;    // The GPS's velocity is to be used (CabinGps::hasVelocity).
    bool rough = false;       // There is one, and a poor one (GpsVelocityGate).
    float knots = 0, track = 0, climbFpm = 0;
    bool airborne = false;
    bool windFound = false;   // HeadingFusion's, true north and east, knots, and its variance.
    float windN = 0, windE = 0, windVariance = 0;
  };
  float knots = NAN;      // Along the nose. NAN when nothing says.
  float rateKnots = NAN;  // The one whose change is the aircraft's. NAN when none is.
  float heldKnots = NAN;
  uint32_t heldAt = 0;

  void update(const Input& in, uint32_t now) {
    knots = rateKnots = NAN;
    if (!in.airborne) heldKnots = NAN;
    // On the ground the wind does not come into it, and a poor speed is all error.
    if (in.velocity || (in.rough && in.airborne && !isfinite(heldKnots))) {
      float t = in.track * .017453293f, north = in.knots * cosf(t), east = in.knots * sinf(t);
      if (in.airborne && in.windFound) {
        float usual = usualWindKt * usualWindKt, known = usual / (usual + fmaxf(0, in.windVariance));
        north -= known * in.windN, east -= known * in.windE;
      }
      // Its climb as well as its way over the ground (SNS-183).
      knots = sqrtf(north * north + east * east + (in.climbFpm / 101.27f) * (in.climbFpm / 101.27f));
      if (in.velocity) rateKnots = knots;
      if (in.airborne && in.velocity) heldKnots = knots, heldAt = now;
      return;
    }
    if (in.airborne && isfinite(heldKnots) && now - heldAt < holdMs) knots = heldKnots;
  }
};
