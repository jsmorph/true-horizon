"""Replace only the alternate-field decision in the disposable P4 sketch."""
from shutil import copyfile
from pathlib import Path


def install(panel, replace, after):
    copyfile("rv32/Decide.h", panel / "Decide.h")
    after("panel.ino", "      chooserShadow::core.report();", '      dwell::reference.report("dwell_state");')
    screen = panel / "GlideScreen.h"
    glide = panel / "Glide.h"
    replace(screen, "void glideTo(const Waypoint& w) {",
            '#include "Decide.h"\nvoid glideTo(const Waypoint& w) {')
    after("GlideScreen.h", "  chooserShadow::core.resetOffers();", "  dwell::words = {};")
    replace(glide, "  Held isShort, shrinking, other;\n  uint16_t offered = noAirport;",
            "  Held isShort, shrinking;")
    replace(glide, "float otherSpareFt, uint32_t now) {",
            "float otherSpareFt, uint32_t now, uint16_t& candidate) {")
    replace(glide, """    bool nowOther = other.update(otherBetter && otherAirport != offered, !otherBetter || otherAirport == offered, 5000, 0, now);
    if (nowShort) {
      // Said together with the field that is in reach, when there is one.
      if (otherBetter) offered = otherAirport;
      return OutOfReach;
    }
    if (nowOther) {
      offered = otherAirport;
      return Better;
    }""", """    candidate = otherBetter ? otherAirport : noAirport;
    if (nowShort) return OutOfReach;""")
    replace(screen, """        Event e = p.watch.update(p.now.spare.ft, p.now.secondsToGo, p.another ? p.other.airport : noAirport,
                                 p.another ? p.other.spare.ft : 0, now);
        p.spareFt = p.spare.update(p.watch.spareFt);
        if (e == OutOfReach)
          glideSay(p.another ? fmt("%s out of reach " DOT " %s is in reach", p.to.ident, airportIdent(p.other.airport))
                             : fmt("%s out of reach", p.to.ident),
                   true);
        else if (e == Better)
          glideSay(fmt("%s is the better field " DOT " %s", airportIdent(p.other.airport), spareWords(p.other.spare.ft)), false);
        else if (e == Shrinking)
          glideSay("Margin shrinking", true);  // How much is left is the bar's.""",
            """        uint16_t candidate = noAirport;
        Event fallback = p.watch.update(p.now.spare.ft, p.now.secondsToGo, p.another ? p.other.airport : noAirport,
                                        p.another ? p.other.spare.ft : 0, now, candidate);
        p.spareFt = p.spare.update(p.watch.spareFt);
        if (isfinite(p.now.spare.ft)) dwell::dispatch(p, now, candidate, fallback);""")
