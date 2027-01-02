"""Run the same paired sensitivity test against unmodified stock glide logic."""
from pathlib import Path
from flight import one,dest
s=Path('../tests/Flights.cpp').read_text()
s=one(s,'#include "flights/Faults.h"','#include "sim/tests/South.h"')
probe=Path('vsim/horizon/Probe.inc').read_text()
block=probe[probe.index('    if (high && doubt'):]
block=one(block,'glide::Result original{},lower{};','const auto &original=first.out, &lower=second.out;')
block=one(one(block,'g1,0,original','g1,0'),'g2,0,lower','g2,0')
s=one(s,'  truth::frame();','''  truth::frame();
  {
    const auto& r=*glide::result;
    bool high=simSensors.faults.gpsHigh,doubt=gpsAltitudeCheck.failing();
    static uint32_t seen=0;
'''+block)
(Path("build/vsim/Stock.cpp")).write_text(one(s,'#include "RenderScreens.cpp"','#include <RenderScreens.cpp>'))
