"""Overlay the unchanged VGC staging recipe in a separate build directory."""
import os
from pathlib import Path
import sys
from shutil import copyfile

sim = sys.argv[1:] == ['sim']
if not sim and sys.argv[1:]:
    raise SystemExit("stage.py [sim]")
os.environ.update(VGC_SIM=str(int(sim)), VGC_HORIZON="1", SCOPE="core")
sys.path.insert(0,"runtime")
sys.argv=["runtime/stage.py","glide"]
recipe=Path(sys.argv[0])
anchor='root = build / ("vgc-demo" if sim else backend)'
if recipe.read_text().count(anchor)!=1:
    raise ValueError("Review staging directory")
ns={}
exec(compile(recipe.read_text().replace(anchor,
    'root = Path("build/vsim") / ("sim" if sim else "horizon")'),str(recipe),"exec"),ns)
panel,replace,after=map(ns.get,("panel","replace","after"))
copyfile("vsim/include/vsim.h",panel/"vsim.h")
copyfile("vsim/horizon/Height.h",panel/"Height.h")
after("Glide.h",'#include "Psram.h"','#include "vsim.h"\n#include "Height.h"')
after("Glide.h","  int16_t toElevationFt = unknownElevation;","  vsimHeight::Ticket height{};")
after("Glide.h","  Field toField;  // The place being flown to.","  vsimHeight::Ticket height{};")
after("Glide.h","      out.altitudeFt = job.altitudeFt;","      out.height = job.height;")
# Preview the current comparison on a private copy. The panel's own update
# occurs after stepGlide, so sample the actual final evidence again below.
actions=panel/"PanelActions.h"
source=actions.read_text()
start=source.index('  float fieldFt = terrainGroundFt(now);',source.index('void noticeTerrain('))
end=source.index('  if (page == Altimeter) gpsAltitudeCheck.acknowledge();',start)
preview=source[start:end].replace("gpsAltitudeCheck.update(","trial.update(")
replace(actions,'void noticeTerrain(uint32_t now, const terrain::Ahead& ahead, AlertInputs& a) {',
    '''uint32_t heightEvidence(const GpsAltitudeCheck& check) {
  if (check.failing() || gpsAltitudeCheck.failing()) return VSIM_FAIL;
  if (!shown.sim || simSettling || !shown.gpsAlt || !isfinite(shown.gpsAltFt) ||
      !gps.updated || check.why!=GpsAltitudeCheck::Judging || check.rough ||
      !isfinite(check.differenceFt) || !isfinite(gps.verticalAccuracyFt) ||
      gps.verticalAccuracyFt<=0) return VSIM_UNKNOWN;
  // Require positive agreement on this comparison. A cleared warning alone
  // can coincide with a persistent 400 ft discrepancy.
  return fabsf(check.differenceFt)<fmaxf(GpsAltitudeCheck::settingFloorFt,
                                        2*gps.verticalAccuracyFt) ? VSIM_PASS : VSIM_FAIL;
}
uint32_t previewHeight(uint32_t now) {
  const auto& s=shown;
  auto trial=gpsAltitudeCheck;
''' + preview + '''  return heightEvidence(trial);
}
void noticeTerrain(uint32_t now, const terrain::Ahead& ahead, AlertInputs& a) {''')
replace(panel/"GlideScreen.h","void stepGlide(uint32_t now) {",
    "uint32_t previewHeight(uint32_t now);\nvoid stepGlide(uint32_t now) {")
after("GlideScreen.h","  a.want = s.place && sure && isfinite(a.altitudeFt);",'''  auto& monitor=vsimHeight::monitor;
  monitor.observe(s.sim,gps.packets,gps.epoch,gps.updated,geometric,previewHeight(now),uint64_t(now)*1000);
  monitor.submit = monitor.submit && a.want && a.altitudeFt==geometric;
  if (monitor.submit) a.height=monitor.latest;''')
after("GlideScreen.h","  p.known = a.want && r.valid && now - r.at < 5000;",'''  monitor.usable=monitor.use(r.height,r.altitudeFt,uint64_t(now)*1000,monitor.evidence) && p.known;''')
after("PanelActions.h","  noticeTerrain(now, ahead, a);",'''  {
    auto& m=vsimHeight::monitor;
    auto& r=*glide::result;
    m.usable=m.use(r.height,r.altitudeFt,uint64_t(now)*1000,heightEvidence(gpsAltitudeCheck)) && m.usable;
  }''')
