// Run the regular desktop renderer, including its screen and guidance checks.
#include "tests/RenderScreens.cpp"

static bool reportShadow(const char* name, const chooserShadow::Stats& s) {
  printf("%s: %u frames, %u differences (%u after gaps), %u baseline misses, %u input errors, "
         "%u runtime errors, %u output errors\n",
         name, s.frames, s.different, s.afterGap, s.baselineMisses, s.badInput, s.failedCall, s.badOutput);
  return s.frames && !s.badInput && !s.failedCall && !s.badOutput;
}

#ifdef HORIZON_SHADOW_CORE
// Dedicated adapter histories keep renderer coverage separate from test input.
// Check the differences themselves, including the original panel decisions.
static void testAdapters() {
  auto& c = chooserShadow::core;
  for (unsigned trial : {0u,1u}) {
    c.resetOffers();
    glide::Watch watch;
    const unsigned before = c.better.differences;
    for (unsigned t=0; t<=25; ++t) {
      uint16_t id = trial == 0 ? (t < 5 ? 1 : 2) : (t >= 8 && t < 16 ? 2 : 1);
      const uint32_t now = 0xfffff000u + 1000*t;
      const auto event = watch.update(100,60,id-1,900,now);
      c.alternative(now,id,false,event == glide::Better);
      const bool announced = c.history->reported[id>>3] & (1u << (id&7));
      assert(announced == (trial == 0 ? t>=10 : id == 2 ? t>=13 : t>=5));
    }
    assert(c.better.differences == before + (trial == 0 ? 2 : 1));
  }
  c.resetOffers();
  c.alternative(0,65535,true,false);
  assert(c.history->reported[8191] == 128);
  c.resetOffers();
  assert(!c.history->reported[8191]);

  AltitudeSelector selector;
  const auto sources = c.sources, escape = c.escapes, advisories = c.encounters;
  for (unsigned t : {0u,1999u,2000u}) {
    uint32_t tick = 0xffffff00u+t;
    const unsigned prior = unsigned(selector.source);
    auto sample = selector.choose(tick,true,1013,tick,true,1000,tick);
    c.altitude(true,true,prior,tick-selector.podSince,unsigned(sample.source));
    assert(sample.source == (t<2000 ? AltitudeSource::Cabin : AltitudeSource::Static));
  }
  assert(c.sources.frames == sources.frames+3 && c.sources.differences == sources.differences);
  FdInputs in{};
  in.heading = 15;
  in.leftClearFt = 200;
  in.rightClearFt = 100;
  in.climbClearFt = 0;
  int8_t side = 0;
  auto choice = FlightDirector::chooseEscape(in,false,side);
  c.escape(0,200,100,true,false,choice == FlightDirector::EscapeTurn ? (side < 0 ? 2 : 3) : int(choice));
  assert(c.escapes.frames == escape.frames+1 && c.escapes.differences == escape.differences);
  for (int kt : {-120,120}) {
    traffic::Encounter e{1,0,float(kt),0,200,0};
    c.advisory(false,1,0,kt,0,200,0,isfinite(traffic::threatSeconds(e,traffic::highLimits)));
  }
  assert(c.encounters.frames == advisories.frames+2 && c.encounters.differences == advisories.differences);

  AirGround flight;
  c.resetFlight();
  traffic::Aircraft contact{};
  const auto trafficBefore = c.alerts.differences, flightBefore = c.phase.differences;
  for (unsigned t : {0u,1u,999u,1000u,9999u,10000u}) {
    flight.update(60,NAN,NAN,t);
    c.air(t,60,NAN,NAN,flight.flyingKt,flight.state);
    contact.judged(true,t);
    c.traffic(true,63,123,t,true,contact.alerted);
  }
  assert(c.alerts.differences > trafficBefore && c.phase.differences > flightBefore);
  c.traffic(true,63,456,11000,true,false);
  assert(c.history->contacts[1][63].state == 1);
  const auto turns = c.lead, holds = c.size;
  for (int angle : {-180,-120,-15,0,45,120,180}) approach::Flyer::lead(110,angle);
  approach::Flyer f;
  f.procedure.count = 1;
  auto& s = f.procedure.steps[0];
  s.kind = approach::Hold;
  s.pathTerm = approach::HM;
  s.x = s.y = s.course = 0;
  s.holdMinutes = 1;
  f.start(0,0);
  f.update(0,0,2000,110);
  assert(c.lead.frames >= turns.frames+7 && c.lead.differences == turns.differences);
  assert(c.size.frames > holds.frames && c.size.differences == holds.differences);
  assert(c.running && !c.faults);
}
#endif

int main(int argc, char** argv) {
#ifdef HORIZON_SHADOW_CORE
  if (!chooserShadow::core.start()) return 2;
#else
  if (!chooserShadow::engine.begin()) return 2;
#endif
  const int code = runScreens(argc, argv);
  const bool first = reportShadow("Primary", chooserShadow::primary);
  const bool second = reportShadow("Alternate", chooserShadow::alternate);
#ifdef HORIZON_SHADOW_CORE
  const auto& c = chooserShadow::core;
  c.report();
  if (!c.running || c.faults || c.tested != chooserShadow::operationCount) return 3;
  testAdapters();
#endif
  chooserShadow::engine.end();
  return code || !first || !second;
}
