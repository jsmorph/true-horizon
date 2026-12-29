"""Convert the showcase page's pictures to WebP in web/site/img, where they are committed.

    python web/refresh/images.py <project root>

Append --pods for a hardware-only refresh of the window and flight pods.
Panel frames stay at the panel's 1024 x 600. Renders and photographs are scaled to fit the page. Drawings (SVG) are copied.
A picture whose source is missing (the approach stills need an
approach pack, the alerts the full terrain store's flights) keeps the committed copy.
"""
import os
import shutil
import sys

from PIL import Image

# (source under the project, name on the page, widest).
PICTURES = [
    # Flown by stills.js in the panel's WebAssembly build: the page's own scenes.
    (".build/stills/display.png", "display", 1024),
    (".build/stills/bugs.png", "bugs", 1024),
    (".build/stills/set-speed.png", "set-speed", 1024),
    (".build/stills/set-heading.png", "set-heading", 1024),
    (".build/stills/set-altitude.png", "set-altitude", 1024),
    (".build/stills/brief.png", "brief", 1024),
    (".build/stills/descent.png", "descent", 1024),
    (".build/stills/final.png", "final", 1024),
    (".build/stills/emergency.png", "emergency", 1024),
    (".build/stills/gliding.png", "glide-turn", 1024),
    (".build/stills/glide.png", "glide-map", 1024),
    (".build/stills/ridge.png", "ridge", 1024),
    (".build/stills/director.png", "director", 1024),
    (".build/stills/pullup.png", "pullup", 1024),
    (".build/stills/airview.png", "airspace-view", 1024),
    (".build/stills/shelves.png", "airspace-profile", 1024),
    (".build/stills/airspace.png", "map", 1024),
    (".build/stills/page-flight.png", "page-flight", 1024),
    (".build/stills/page-aircraft.png", "page-aircraft", 1024),
    (".build/stills/page-calibrate.png", "page-calibrate", 1024),
    (".build/stills/page-systems.png", "systems", 1024),
    (".build/stills/page-pod.png", "page-pod", 1024),
    (".build/stills/page-navdata.png", "page-navdata", 1024),
    (".build/stills/page-blackbox.png", "page-blackbox", 1024),
    (".build/stills/page-storage.png", "page-storage", 1024),
    (".build/stills/page-simulator.png", "page-simulator", 1024),
    (".build/stills/panel-att.png", "panel-att", 1024),
    (".build/stills/gps-turn.png", "gps-turn", 1024),
    (".build/stills/traffic-near.png", "alert-nearby-traffic", 1024),
    (".build/stills/traffic.png", "alert-traffic", 1024),
    (".build/stills/traffic-map.png", "traffic-map", 1024),
    (".build/stills/denali.png", "denali", 1024),
    (".build/stills/canyon.png", "canyon", 1024),
    # Each alert's first frame, flown by the end-to-end flights over the full terrain store (tools/flights.sh).
    (".build/flights-png/sys-warnend-alert-terrain.png", "alert-terrain", 1024),
    (".build/flights-png/cedar-hill-alert-obstacle.png", "alert-obstacle", 1024),
    (".build/flights-png/cytz-tower-chevrons-escape-warning.png", "alert-pull-up", 1024),
    (".build/flights-png/pae-sink-rate-alert-sink-rate.png", "alert-sink-rate", 1024),
    (".build/flights-png/dep-goaround-alert-don-t-sink.png", "alert-dont-sink", 1024),
    (".build/flights-png/std-too-low-alert-too-low.png", "alert-too-low", 1024),
    (".build/flights-png/bfi-rnav-14r-alert-500-ft.png", "alert-500-ft", 1024),
    (".build/flights-png/gnd-engine-here-alert-terrain.png", "alert-landing-here", 1024),
    (".build/flights-png/abn-stall-turn-alert-stall.png", "alert-stall", 1024),
    (".build/flights-png/dep-slow-alert-airspeed-low.png", "alert-airspeed-low", 1024),
    (".build/flights-png/std-bank-angle-alert-bank-angle.png", "alert-bank-angle", 1024),
    (".build/flights-png/abn-spiral-alert-roll-left.png", "alert-roll-left", 1024),
    (".build/flights-png/ups-knife-edge-alert-pitch-up.png", "alert-pitch-up", 1024),
    (".build/flights-png/cov-vertical-alert-unusual-attitude.png", "alert-unusual-attitude", 1024),
    (".build/flights-png/abn-overspeed-alert-caution-speed.png", "alert-caution-speed", 1024),
    (".build/flights-png/abn-overspeed-alert-overspeed.png", "alert-overspeed", 1024),
    (".build/flights-png/abn-laser-final-alert-approaching-minimums.png", "alert-approaching-minimums", 1024),
    (".build/flights-png/abn-baro-app-300-alert-minimums.png", "alert-minimums", 1024),
    (".build/flights-png/pae-low-slow-alert-glidepath.png", "alert-glidepath", 1024),
    (".build/flights-png/pae-go-around-alert-missed-approach.png", "alert-missed-approach", 1024),
    (".build/flights-png/abn-jam-final-alert-gps-lost.png", "alert-gps-lost", 1024),
    (".build/flights-png/abn-link-final-alert-pod-lost.png", "alert-pod-lost", 1024),
    (".build/flights-png/flt-ms5525-silent-alert-airspeed-fail.png", "alert-airspeed-fail", 1024),
    (".build/flights-png/flt-pod-cell-alert-pod-battery.png", "alert-pod-battery", 1024),
    (".build/flights-png/abn-pitot-climb-alert-ias-disagree.png", "alert-ias-disagree", 1024),
    (".build/flights-png/abn-static-desc-alert-alt-disagree.png", "alert-alt-disagree", 1024),
    (".build/flights-png/cov-att-disagree-alert-att-disagree.png", "alert-att-disagree", 1024),
    (".build/flights-png/abn-att-climb-alert-attitude-fail.png", "alert-attitude-fail", 1024),
    (".build/flights-png/abn-baro-1000-alert-check-altimeter.png", "alert-check-altimeter", 1024),
    (".build/flights-png/abn-gps-final-alert-terrain-n-a.png", "alert-terrain-na", 1024),
    (".build/flights-png/cov-terrain-fail-alert-terrain-fail.png", "alert-terrain-fail", 1024),
    # Synthetic vision over the full terrain store, with the full airspace store (tests/TerrainScenes.cpp,
    # then tools/screens.py into .build/scenes-png).
    (".build/scenes-png/terrain-obstacles.png", "towers", 1024),
    (".build/scenes-png/airspace-flight-restricted.png", "airspace-restricted", 1024),
    (".build/scenes-png/airspace-seattle-sheet.png", "airspace-card", 1024),
    # Rendered by the desktop build (tests/RenderScreens.cpp) for the 7-inch glass.
    (".build/scenes-png/direct-plan-selected.png", "flight-plan", 1024),
    (".build/scenes-png/flight-battery-low.png", "alert-battery-low", 1024),
    # Hardware: photographs of what is built, renders of what is designed.
    ("hardware/photos/pod-mk0.jpg", "pod-mk0", 1200),
    ("hardware/photos/pod-mk1.jpg", "pod-mk1-photo", 1400),
    ("hardware/pod-mk1/preview/hero.png", "pod-mk1", 1200),
    ("hardware/pod-mk1/preview/open.png", "pod-mk1-open", 1200),
    ("hardware/pod-mk1/wiring/complete.png", "pod-mk1-wiring", 1400),
    *[(f".build/mk1b-showcase/{view}.png", f"pod-mk1b-{view}", 2560)
      for view in ("hero", "lift", "internals", "tail", "pitot", "pack", "silicon", "dock")],
    ("hardware/pod-mk1b/Layout.png", "pod-mk1b-layout", 2900),
    ("hardware/breakout-build/pod-diagram.svg", "pod-mk1b-diagram", 0),
    ("hardware/pod-mk2/renders/hero.jpg", "pod-mk2", 2240),
    *[(f"hardware/pod-mk2/renders/{view}.jpg", f"pod-mk2-{view}", 2240)
      for view in ("wing", "exploded", "inside", "deck", "section", "nose")],
    ("hardware/pod-mk2/diagram.svg", "pod-mk2-diagram", 0),
    ("hardware/pod-mk3/wireframe.svg", "pod-mk3-wireframe", 0),
    ("hardware/photos/cabin-v0.jpg", "cabin-v0", 1200),
    ("hardware/photos/cabin-v1.jpg", "cabin-v1", 1200),
    ("hardware/photos/cabin-v2.jpg", "cabin-v2-photo", 1600),
    ("hardware/photos/cabin-v2-left.jpg", "cabin-v2-photo-left", 1600),
    ("hardware/photos/cabin-v2-right.jpg", "cabin-v2-photo-right", 1600),
    *[(f"hardware/cabin-unit-v2/renders/{view}.jpg", name, 2240)
      for view, name in (("01-front", "cabin-v2"), ("02-rear", "cabin-v2-rear"), ("04-exploded", "cabin-v2-exploded"),
                         ("05-inside", "cabin-v2-inside"), ("11-bank", "cabin-v2-bank"), ("15-compass-open", "cabin-v2-compass"), ("21-sled", "cabin-v2-sled"))],
]


def main():
    root = sys.argv[1]
    out = os.path.join(root, "web", "site", "img")
    os.makedirs(out, exist_ok=True)
    kind = lambda source: ".svg" if source.endswith(".svg") else ".webp"
    total, made = 0, 0
    pictures = PICTURES
    if "--pods" in sys.argv[2:]:
        pictures = [p for p in PICTURES if p[1].startswith(("pod-mk1b-", "pod-mk2", "pod-mk3"))]
    for source, name, widest in pictures:
        path = os.path.join(out, name + kind(source))
        if not os.path.exists(os.path.join(root, source)):
            print(f"{source} is missing: " + ("kept the committed " + os.path.basename(path) if os.path.exists(path) else "the page has no " + name + " picture"))
            continue
        if source.endswith(".svg"):  # drawings are served as they are
            shutil.copyfile(os.path.join(root, source), path)
            total += os.path.getsize(path)
            made += 1
            continue
        image = Image.open(os.path.join(root, source)).convert("RGB")
        if image.width > widest:
            image = image.resize((widest, round(image.height * widest / image.width)), Image.LANCZOS)
        image.save(path, "WEBP", quality=92 if name.startswith(("pod-mk1b-", "pod-mk2")) else 88, method=6)
        total += os.path.getsize(path)
        made += 1
    print(f"{made} of {len(pictures)} pictures made, {total / 1e6:.2f} MB")


if __name__ == "__main__":
    main()
