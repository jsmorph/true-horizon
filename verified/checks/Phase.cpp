// Whole synthetic histories against the original implementations. Each
// record includes the raw input as well as the panel's observable answer.
#include "PanelAlerts.h"
#include "Traffic.h"
#include <cstdio>
#include <initializer_list>

static float sensor(int x) { return x < 0 ? NAN : float(x); }

int main() {
  for (unsigned start : {0u, 1u, 0xfffffff0u}) {
    AirGround a;
    traffic::Aircraft t{};
    for (unsigned dt : {0u, 1u, 999u, 1000u, 1001u, 4000u, 7000u, 9999u, 10000u, 10001u}) {
      a.update(60, NAN, NAN, start + dt);
      t.judged(true, start + dt);
      std::printf("start %u %u %d %d\n", start, dt, a.state, t.alerted);
    }
  }
  for (int i : {-1, 0, 45, 46, 50, 51})
    for (int g : {-1, 0, 24, 25, 26, 45, 46, 50, 51})
      for (int h : {-1, 0, 5, 6, 10, 11, 99, 100, 200, 201})
        for (auto s : {AirGround::Unknown, AirGround::Ground, AirGround::Airborne}) {
          AirGround a;
          a.state = a.candidate = s;
          for (unsigned dt : {0u, 999u, 1000u, 9999u, 10000u, 10999u, 11000u}) {
            a.update(sensor(i), sensor(g), sensor(h), 123 + dt);
            std::printf("air %d %d %d %d %u %d\n", s, i, g, h, dt, a.state);
          }
        }
  // Single long trace, including a wrap between observations.
  traffic::Aircraft t{};
  unsigned now = 0xffffff00u;
  for (int n = 0; n < 240; n++) {
    int p = n % 28 < 12;
    t.judged(p, now);
    std::printf("watch %u %d %d\n", now, p, t.alerted);
    now += 250;
  }
  for (int mode : {0, 1}) {
    traffic::Aircraft a{};
    a.judged(true, 1000);
    a.judged(mode, mode ? 2000 : 1500);
    a.judged(true, mode ? 6000 : 2000);
    std::printf("gap %d %d\n", mode, a.alerted);
  }
}
