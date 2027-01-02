"""Inject assertions into the real synthetic end-to-end fault flight."""
from pathlib import Path
dest=Path('build/vsim/sim/tests')
dest.mkdir(parents=True,exist_ok=True)
def one(text,a,b):
    if text.count(a)!=1:raise ValueError(a)
    return text.replace(a,b)
faults=Path('../tests/flights/Faults.h').read_text()
(dest/'South.h').write_text(one(faults,'abnormal::startAt(f.name, 47.700, -122.300, 4000, 0);',
    'abnormal::startAt(f.name, 47.642, -122.300, 4000, 180);'))
s=Path('../tests/Flights.cpp').read_text()
s=one(s,'#include "flights/Faults.h"','#include "South.h"')
s=one(s,'#undef main','''#undef main
#include "VgcImage.h"
#include "Emulated.h"
#include "vsim/tests/rv32.h"
#include <cassert>''')
s=one(s,'int main(int argc, char** argv) {','''int main(int argc, char** argv) {
  if (!chooserShadow::core.start()) return 3;''')
s=one(s,'  truth::frame();','  truth::frame();\n'+Path('vsim/horizon/Delayed.inc').read_text()+Path('vsim/horizon/Probe.inc').read_text())
(dest/'Flights.cpp').write_text(s)
