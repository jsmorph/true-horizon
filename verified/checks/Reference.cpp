// Differential fixtures for the quantized subset of the panel calculations.
// These answers come from the unmodified headers. All inputs are synthetic.
#include "AirInstruments.h"
#include "FlightDirector.h"
#include "Traffic.h"
#include <cstdio>
#include <initializer_list>

static unsigned clearance(float feet) { return isfinite(feet) ? unsigned(1048576 + 16 * feet) : 0; }

int main() {
  AltitudeSelector selector{};
  for (unsigned i = 0; i < 500; ++i) {
    const unsigned now = i * 250;
    const bool pod = i % 17 != 7, cabin = i % 23 != 22;
    auto pick = selector.choose(now, pod, 1013.25f, now, cabin, 1000.f, now);
    std::printf("altitude %d %d %u %u\n", pod, cabin, now, unsigned(pick.source));
  }

  const float points[] = {NAN, -301, -151, -1, 0, 1, 149, 150, 151, 300, 301};
  for (float climb : points)
    for (float left : points)
      for (float right : points)
        for (bool heading : {false, true})
          for (bool glide : {false, true}) {
            FdInputs inputs{};
            inputs.heading = heading ? 0.f : NAN;
            inputs.climbClearFt = climb;
            inputs.leftClearFt = left;
            inputs.rightClearFt = right;
            int8_t side;
            auto pick = FlightDirector::chooseEscape(inputs, glide, side);
            int result = pick == FlightDirector::EscapeTurn ? (side < 0 ? 2 : 3) : int(pick);
            std::printf("escape %u %u %u %d %d %d\n", clearance(climb), clearance(left), clearance(right),
                        heading, glide, result);
          }

  for (bool low : {false, true})
    for (int north : {10, 20, 55, 100, 120, 135, 200, 260})
      for (int east : {0, 40, 110})
        for (int vn : {-180, -120, 0, 90})
          for (int height : {-901, 0, 600, 800, 901})
            for (int rate : {-3000, 0, 3000}) {
              traffic::Encounter e{north / 100.f, east / 100.f, float(vn), 0, float(height), float(rate)};
              float seconds = traffic::threatSeconds(e, low ? traffic::lowLimits : traffic::highLimits);
              std::printf("traffic %d %d %d %d 0 %d %d %d\n", low, north, east, vn, height, rate,
                          int(isfinite(seconds)));
            }
}
