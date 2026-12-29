"""The straight-on picture from behind for the wiring page, 6 px a millimetre, and where each part is in it."""
import json, sys
from pathlib import Path
import fixture as X
from fixture import Y
K, HALF, MID = 6, 93, 33                    # px a mm; half the width shown; height of its middle, from the glass's middle
parts, b, bad = X.main()
items = [(s, c) for s, c in parts.values()] + [(s, c) for s, c, _ in b.values()]
X.picture(items, sys.argv[1], (0, 0, -600), size=(2 * HALF * K, 2 * HALF * K), look=(0, Y + MID, -20), flat=HALF)
at = lambda x0, x1, y0, y1: [round((HALF - x1) * K), round((HALF - (y1 - MID)) * K), round((x1 - x0) * K), round((y1 - y0) * K)]
span = lambda m: at(m.span()[0][0], m.span()[1][0], m.span()[0][1] - Y, m.span()[1][1] - Y)
w, h, (cx, cy) = X.BEE
l, t, _ = X.PACK
print(json.dumps({"gps": span(X.NEO), "ism": span(X.ISM), "bmp": span(X.BMP), "mmc": at(-14, 14, X.MMC_Y - 4, X.MMC_Y + 6), "bee": at(cx - w / 2, cx + w / 2, cy - h / 2, cy + h / 2),
  "sma": at(X.SMA[0] - 12, X.SMA[0] + 12, 40, 64), "pack": at(X.PACK_X - l / 2, X.PACK_X + l / 2, -30.5, 29.5), "spk": at(-76, -56, -19.5, 10.5),
  "scr1": at(80, 91, 43.5, 54.5), "scr2": at(-91, -80, 43.5, 54.5), "foot1": at(80, 91, -54.5, -43.5), "foot2": at(-91, -80, -54.5, -43.5)}))
