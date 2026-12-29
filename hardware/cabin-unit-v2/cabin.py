"""The cabin unit's printed parts, in CadQuery. `python cabin.py` lists them.

Every part is built where it sits in the assembled unit. See params.py for the axes.
Three parts make the case. The shell is the front and all four walls: the panel goes in from behind and rests on it.
The sled lies behind the panel and carries the sensors and both receivers. The bank slides into a bay of its own behind it.
Four screws go through the sled and the panel's own corner holes into the shell; four more hold the cover.
Rules kept here: 0.8 mm or more between a board and plastic that does not hold it, walls of 1.2 mm or more,
0.8 mm or more off every edge a hand meets.
"""
import math
from pathlib import Path

import cadquery as cq

import params as P

HERE = Path(__file__).resolve().parent
FONT = "Arial"
Y = P.YC


# ---- helpers: depth d is behind the glass, CAD z = -d ------------------------
def box(x0, x1, y0, y1, d0, d1):
    return cq.Workplane("XY").box(x1 - x0, y1 - y0, d1 - d0, centered=False).translate((x0, y0, -d1))


def rbox(x0, x1, y0, y1, d0, d1, r):
    return box(x0, x1, y0, y1, d0, d1).edges("|Z").fillet(r)


def rod(x, y, d0, d1, r):                           # along depth
    return cq.Workplane("XY", origin=(x, y, -d1)).circle(r).extrude(d1 - d0)


def rod_x(x0, x1, y, d, r):
    return cq.Workplane("YZ", origin=(x0, y, -d)).circle(r).extrude(x1 - x0)


def rod_y(x, y0, y1, d, r):
    return cq.Workplane("XZ", origin=(x, y0, -d)).circle(r).extrude(-(y1 - y0))


def slab(d0, d1, grow=0.0):
    """The case outline between two depths."""
    return rbox(-P.W / 2 - grow, P.W / 2 + grow, -grow, P.H + grow, d0, d1, P.R + grow)


def core_box(d0, d1, gap=0.0):
    """The inside of the walls between two depths."""
    g = P.WALL + gap
    return rbox(-P.W / 2 + g, P.W / 2 - g, g, P.H - g, d0, d1, P.R - g)


def side_poly(x0, x1, pts):
    """Prism along x from (y, d) points."""
    return cq.Workplane("YZ", origin=(x0, 0, 0)).polyline([(y, -d) for y, d in pts]).close().extrude(x1 - x0)


def top_poly(y0, y1, pts):
    """Prism along y from (x, d) points."""
    return cq.Workplane("XZ", origin=(0, y0, 0)).polyline([(x, -d) for x, d in pts]).close().extrude(-(y1 - y0))


def csk(x, y, d, r=3.2):
    """Countersink in a face at depth d, opening to the back."""
    return cq.Workplane("XY", origin=(x, y, -d - 0.01)).circle(r).workplane(offset=1.7).circle(1.7).loft()


def text(s, size, depth, x, y, d_face, rear=False, halign="center"):
    if rear:
        w = cq.Workplane(cq.Plane(origin=(x, y, -d_face), xDir=(-1, 0, 0), normal=(0, 0, -1)))
    else:
        w = cq.Workplane("XY", origin=(x, y, -d_face))
    return w.text(s, size, -depth, combine=False, font=FONT, kind="bold", halign=halign, valign="center")


def side_text(s, size, y, d, side=-1):
    """Cut into a side wall, read from that side."""
    pl = cq.Plane(origin=(side * P.W / 2, y, -d), xDir=(0, 0, -side), normal=(side, 0, 0))
    return cq.Workplane(pl).text(s, size, -0.5, combine=False, font=FONT, kind="bold", valign="center")


def top_text(s, size, x, d):
    return cq.Workplane(cq.Plane(origin=(x, P.H, -d), xDir=(1, 0, 0), normal=(0, 1, 0))) \
        .text(s, size, -0.5, combine=False, font=FONT, kind="bold", valign="center")


def union(parts):
    out = parts[0]
    for p in parts[1:]:
        out = out.union(p)
    return out


# ---- shell ---------------------------------------------------------------------
def shell_name():
    """Flush front lettering: the unit's name."""
    return text("TRUE HORIZON", 4.4, P.INLAY, P.MARK[0] + 6.8, P.MARK[1], P.FACE, halign="left")


def shell_horizon():
    """Attitude symbol left of the name: sky and ground split by the horizon line."""
    x, y = P.MARK
    d = P.FACE
    ring = rod(x, y, d, d + P.INLAY, 1.7).cut(rod(x, y, d, d + P.INLAY, 0.9))
    return ring.union(box(x - 4.3, x + 4.3, y - 0.4, y + 0.4, d, d + P.INLAY))


def cone(x, y, d, r, r1):
    """Lead-in for a screw or an insert, at a face that looks to the back."""
    return cq.Workplane("XY", origin=(x, y, -d - 0.01)).circle(r).workplane(offset=0.6).circle(r1).loft()


def roof_slot(x, grow=0.0):
    """The roof's opening under an antenna, open to the back. At the GPS it is wide enough for the antenna's base."""
    w, r = P.SLOT + grow, (P.GPS_HOLE if x > 0 else P.SLOT) + grow
    return rod_y(x, P.Y1 - 1, P.H + 1, P.ANT_D, r).union(box(x - w, x + w, P.Y1 - 1, P.H + 1, P.ANT_D, 60))


X_USB = 89.9
SWITCH_RAIL = (13.1, 15.1)              # d of the switch slider's rail and neck


def shell():
    """Front and walls in one piece. Prints on its face without support."""
    b = slab(P.FACE, P.D_IN).faces(">Z").edges().chamfer(1.3)
    g, l = P.GLASS, P.LAP
    b = b.cut(rbox(g[0] + l, g[1] - l, g[2] + l, g[3] - l, P.FACE - 1, 20, 1.0))        # the lip covers the glass by this much
    b = b.cut(rbox(g[0] - 0.3, g[1] + 0.3, g[2] - 0.3, g[3] + 0.3, P.LIP, 20, 0.8))
    b = b.cut(box(P.FLEX[0] - 1.0, P.FLEX[1] + 1.0, g[2] - 1.9, g[2] + 1, P.LIP, 20))     # the flat cables fold here
    b = b.cut(core_box(P.PCB_D[0], 60))
    for x, y in P.PCB_HOLES:
        b = b.cut(rod(x, y, 0.2, 7, P.M3)).cut(cone(x, y, P.PCB_D[0], 1.7, P.M3))
    # left wall: both USB-C sockets, the panel's own charge and power lights between them, and the switch
    for y in P.USB:
        b = b.cut(cq.Workplane("YZ", origin=(-100, y, -P.USB_D)).slot2D(14.6, 7.6, 0).extrude(12))
        b = b.cut(cq.Workplane("YZ", origin=(-P.W / 2 - 0.01, y, -P.USB_D)).slot2D(16.2, 9.2, 0).workplane(offset=0.8).slot2D(14.6, 7.6, 0).loft())
        b = b.cut(box(-X_USB, -88, y - 5.4, y + 5.4, 6.2, 60))          # the sockets stand past the board's edge: a groove to slide in by
    b = b.cut(rod_x(-100, -88, Y, 8.6, 1.4))
    b = b.cut(box(-86.4, -82.8, Y - 38.0, Y - 26.4, 4.2, 7))           # pins of the UART3 socket come through the board
    x, y, t = P.SWITCH
    s = 3.2 + t + 0.4
    r0, r1 = SWITCH_RAIL
    b = b.cut(box(-100, -88, y - s, y + s, r0 - 0.15, r1 + 0.2))
    b = b.cut(box(-X_USB - 0.3, -88, y - 7.4 - t - 0.4, y + 7.4 + t + 0.4, r0 - 0.15, r1 + 0.2))      # the groove its rail runs in, blind from outside
    b = b.cut(cq.Workplane("YZ", origin=(-P.W / 2 - 0.01, y, -(r0 + r1) / 2)).rect(2 * s + 3.0, 6.0).workplane(offset=0.4).rect(2 * s + 2.2, 5.2).loft())      # a dish for the thumb
    # the memory card goes in from below
    x0, x1 = P.CARD
    b = b.cut(box(x0, x1, -1, g[2] + 0.4, 3.0, P.CARD_D - 0.2).edges("|Y").fillet(3.0))
    b = b.cut(cq.Workplane("XZ", origin=((x0 + x1) / 2, -0.01, -(P.CARD_D + 2.8) / 2)).rect(x1 - x0 + 2.4, P.CARD_D - 0.8).workplane(offset=-1.2).rect(x1 - x0, P.CARD_D - 3.2).loft())
    for s in (-1, 1):                               # antennas: slots the sockets slide in through, and pegs for the left ring
        b = b.cut(roof_slot(s * P.ANT_X))
    for q in (-1, 1):
        b = b.union(rod_y(-P.ANT_X + q * P.COLLAR[2], P.H - 0.5, P.H + 1.3, P.ANT_D, P.COLLAR[3]))
    # compass post: two screws from inside, and the way in for its lead, which then runs flat along the roof
    fc = P.POST_FOOT
    b = b.cut(rbox_y(-4.7, 4.7, P.Y1 - 1, 130, fc - 3.1, fc + 3.1, 1.2)).cut(box(0, 47.0, P.Y1 - 1, P.Y1 + 1.0, fc - 3.1, fc + 5.9))
    for x, d in P.POST_SCREWS:
        b = b.cut(rod_y(x, 100, 130, d, 1.7)).cut(cq.Workplane("XZ", origin=(x, P.Y1 - 0.01, -d)).circle(3.2).workplane(offset=-1.7).circle(1.7).loft())
    for i in range(9):                              # cool air in along the floor
        b = b.cut(cq.Workplane("XZ", origin=(-40.0 + 10.0 * i, -1, -21.0 - P.GAP)).slot2D(9.0, 2.2, 90).extrude(-5))
    (bx, by), (l, w, t) = P.BANK_AT, P.BANK_SIZE
    b = b.cut(box(X_BANK, 200, by - 0.7, by + w + 0.7, P.BANK_D - 0.5, 90))      # the bank's way in
    b = b.cut(rod_x(88, 100, *P.LATCH, 1.7))
    b = b.cut(box(bx + P.BUTTON[0], bx + P.BUTTON[1], -1, P.Y0 + 0.1, P.PORT_D - 9.0, P.PORT_D + 9.0).edges("|Y").fillet(3))      # its button and display, from below
    return b.cut(shell_name()).cut(shell_horizon())


X_BANK = P.X_IN - 0.5


def rbox_y(x0, x1, y0, y1, d0, d1, r):
    return box(x0, x1, y0, y1, d0, d1).edges("|Y").fillet(r)


# ---- sled -----------------------------------------------------------------------
def pads():
    """Where the sled reaches forward to the panel's corners."""
    return P.PCB_HOLES


def sled(boards):
    """One flat plate. Everything stands on its back, so it prints as it lies."""
    from modules import used
    p0, p1 = P.P0, P.P1
    x0, x1, y0, y1 = -88.6, 88.6, P.Y0 + 0.5, P.Y1 - 0.5
    b = rbox(x0, x1, y0, y1, p0, p1, P.R - P.WALL - 0.2)
    hole = lambda x0, x1, y0, y1, r=1.2: rbox(x0, x1, Y + y0, Y + y1, p0 - 1, p1 + 0.01, r)
    # the panel's taller parts, and the ways to its plugs
    for q in ((-75.6, -68.8, 30.8, 51.0), (-60.1, -53.3, 30.8, 51.0), (41.4, 55.6, 42.8, 51.2), (63.4, 77.6, 42.8, 51.2), (-87.6, -79.6, -39.6, -24.8), (80.9, 87.6, -39.4, -15.6),
              (-77.6, -67.4, -51.0, -28.4), (-61.4, -51.4, -51.0, -28.4), (47.8, 57.7, -51.0, -31.0), (-18.0, 18.0, -52.0, -15.4)):
        b = b.cut(hole(*q))
    # corner screws: heads sunk 1 mm, rings under them reach the panel (they are separate, so the plate prints flat)
    for x, y in pads():
        b = b.cut(rod(x, y, 0, 60, 1.7)).cut(rod(x, y, p1 - 1.0, 60, 3.3)).cut(rod(x, y, 0, p0 + 0.6, P.SPACER[1] + 0.1))
    b = b.cut(rod_y(P.ANT_X, y1 - 1.6, 200, P.ANT_D, P.GPS_RING[0] + 0.2))              # an antenna whose base sits low
    # switch: a window for the slider, bridged behind so that it cannot fall off the knob
    x, y, t = P.SWITCH
    b = b.cut(box(-90, -80.0, y - 8.6, y + 8.6, p0 - 1, p1 + 0.01))
    yoke = box(-88.4, -79.9, y - 11.2, y + 11.2, p1 - 0.1, p1 + 2.3).cut(box(-90, -80.6, y - 8.6, y + 8.6, p0, p1 + 0.7))
    b = b.union(yoke)
    for x, y in TIES:                                # a cable tie holds the wires down here
        for o in (-2.6, 2.6):
            b = b.cut(box(x + o - 0.9, x + o + 0.9, y - 1.9, y + 1.9, p0 - 1, p1 + 1))
    for x, y in P.BAY_SCREWS:                        # the bay stands on these
        b = b.union(rod(x, y, p1 - 0.1, P.BAY_D[0], 3.6)).cut(rod(x, y, p0 - 1, 60, P.M3)).cut(cone(x, y, P.BAY_D[0], 1.7, P.M3))
    x, y = BAY_PEG
    b = b.union(rod(x, y, p1 - 0.1, P.BAY_D[0], 3.1)).union(rod(x, y, P.BAY_D[0] - 0.1, P.BAY_D[0] + 3.0, 1.5).faces("<Z").chamfer(0.5))
    # boards on posts
    for m in boards:
        (a0, b0, lo), (a1, b1, _) = m.span()
        for hx, hy in used(m):
            x, y, _ = m.point(hx, hy)
            r, pilot = (2.9, P.M3) if m.screw >= 3 else (2.5, P.M25)
            b = b.union(rod(x, y, p1 - 0.1, lo, r)).cut(rod(x, y, p0 - 1, lo + 1, pilot))
        if m.name in ("ISM330DHCX", "BMP580"):       # both its holes are along one edge: two rests under the other
            for x in (a0 + 2.6, a1 - 2.6):
                b = b.union(box(x - 1.6, x + 1.6, b0 + 0.4, b0 + 3.2, p1 - 0.1, lo))
        if m.name.startswith("ADSBee"):
            for x, sx in ((a0, 1), (a1, -1)):
                for y, sy in ((b0, 1), (b1, -1)):
                    if y > Y + 30:                   # over a socket of the panel's
                        continue
                    e = box(*sorted((x - sx * 1.5, x + sx * 4)), *sorted((y - sy * 1.5, y + sy * 4)), p1 - 0.1, lo + 1.4).cut(box(a0 - 0.3, a1 + 0.3, b0 - 0.3, b1 + 0.3, p1, 60))
                    b = b.union(e)
        if m.name.startswith("NEO"):                 # its upper end stands here, and a foot on the cover holds it down
            b = b.union(box(*NEO_REST, p1 - 0.1, lo))
    return b


TIES = [(-24.0, 33.0), (24.0, 33.0), (-24.0, 57.0), (-49.0, 74.0), (17.0, 66.0)]
BAY_PEG = (45.4, 98.0)                               # holds the bay's upper right corner sideways


def spacers(single=False):
    """Four rings between the sled and the panel's corners. A peg on each holds it in the sled while you work."""
    r, q = P.SPACER
    one = lambda x, y: rod(x, y, P.PCB_D[1] + 0.02, P.P0, r).union(rod(x, y, P.P0 - 0.1, P.P0 + 0.5, q)).cut(rod(x, y, 0, 60, 1.7))
    return one(*pads()[0]) if single else union([one(x, y) for x, y in pads()])


def slider():
    """Moves the panel's own switch, with its neck through the wall. Shown ON, up.

    Its rail runs in a groove of the wall and its body between the switch and the sled's bridge, so it can only go up and down.
    It is set down right of its place, then pushed left: the notch under it takes the knob from the side."""
    x, y, t = P.SWITCH
    y += t
    r0, r1 = SWITCH_RAIL
    b = box(-88.8, -80.9, y - 7.4, y + 7.4, 10.95, P.P1 + 0.5)
    b = b.union(box(-X_USB, -88.7, y - 7.4, y + 7.4, r0, r1)).union(box(-92.4, -88.7, y - 3.0, y + 3.0, r0, r1))
    for q in (-1.8, 0, 1.8):                         # ridges for the thumb
        b = b.union(box(-93.2, -92.3, y + q - 0.45, y + q + 0.45, r0, r1))
    return b.cut(box(-95, x + 0.95, y - 0.87, y + 0.87, 10, r0 - 0.1))


NEO_REST = (57.0, 62.4, Y + 40.0, Y + 49.0)          # between the panel's two sockets


# ---- cover -------------------------------------------------------------------------
def grille():
    """Speaker slots, drawn as an attitude indicator: pitch ladder above, ground below."""
    cx, cy = P.SPK_AT
    k, rows = P.SPK[0] / 30.0, int(P.SPK[1] / 10)
    bar = lambda x0, x1, y, t: box(cx + x0, cx + x1, cy + y - t / 2, cy + y + t / 2, P.D_IN - 1, P.D + 1)
    cuts = [bar(-13 * k, -2.0, 0, 1.6), bar(2.0, 13 * k, 0, 1.6)]
    for i, half in ((1, 5.0), (2, 8.0)):
        cuts += [bar(-half * k, -1.2, 3.2 * i, 1.4), bar(1.2, half * k, 3.2 * i, 1.4)]
    for i in range(1, rows + 1):
        half = 13 * k * math.sqrt(max(0, 1 - (3.2 * i / (P.SPK[1] / 2 + 0.6)) ** 2))
        cuts.append(bar(-half, half, -3.2 * i, 1.4))
    return union(cuts)


def back_horizon():
    """First layer of the back: the horizon line, right across, with the attitude ring."""
    d, y = P.D - P.BACK_INLAY, Y + 8.0
    ring = rod(0, y, d, P.D, 9.0).cut(rod(0, y, d, P.D, 7.0))
    return ring.union(box(-P.W / 2 + 3.0, P.W / 2 - 3.0, y - 0.9, y + 0.9, d, P.D))


def cover():
    """The back. Flat on the bed; its edge fits inside the walls."""
    b = slab(P.D_IN + 0.02, P.D).faces("<Z").edges().chamfer(1.9)
    rim = core_box(P.D_IN - 1.8, P.D_IN + 0.1, 0.25).cut(core_box(P.D_IN - 3, P.D_IN + 1, 1.65))
    for x, y in P.COVER_SCREWS:
        rim = rim.cut(rod(x, y, 0, 60, 4.4))
    b = b.union(rim)
    for s in (-1, 1):                               # tongues that close the roof's slots behind the antennas
        x = s * P.ANT_X
        w = P.SLOT - 0.2
        t = box(x - w, x + w, P.Y1 + 0.15, P.H - 0.05, P.ANT_D, P.D_IN + 0.1).cut(rod_y(x, 100, 130, P.ANT_D, (P.GPS_HOLE if s > 0 else P.SLOT) + 0.05))
        b = b.union(t)
    for x, y in P.COVER_SCREWS:
        b = b.cut(rod(x, y, 0, 60, 1.75)).cut(csk(x, y, P.D, 3.3))
    b = latch_block(b.cut(grille()))                 # foam tape holds the speaker over its slots
    x0, x1, y0, y1 = NEO_REST                        # with 1.5 mm foam under it
    b = b.union(box(x0, x1, y0 + 1, y1 - 1, P.ANT_D - 0.65 + 1.0, P.D_IN + 0.1))
    for i in range(21):                             # raked vents over the top strip, where the warm air goes
        x = -60.0 + 6.0 * i
        if abs(x) < 38 or abs(x) > 51:
            b = b.cut(cq.Workplane("XY", origin=(x, Y + 40.5, -P.D - 1)).slot2D(17.0, 2.2, 78).extrude(4))
    b = b.cut(text("TRUE HORIZON", 7.0, 0.5, 8, Y - 14.0, P.D, rear=True)).cut(text("EXPERIMENTAL", 3.8, 0.5, 8, Y - 23.0, P.D, rear=True))
    return b.cut(back_horizon())


def latch_block(b):
    """A block inside the cover for the latch's screw, and room for a thumb on the bank."""
    (bx, by), (l, w, t) = P.BANK_AT, P.BANK_SIZE
    y, d = P.LATCH
    b = b.union(box(81.4, 88.8, y - 4.6, y + 5.0, 30.5 + P.GAP, P.D_IN + 0.1)).cut(rod_x(88.8 - P.INSERT[1], 89.5, y, d, P.INSERT[0] / 2))
    b = b.cut(rod(P.W / 2 + 3, by + w / 2, 30, 80, 14.0))
    return b.cut(box(84.5, 100, by - 2.5, by + w + 2.5, 0, P.D_IN))


BAY_X = P.X_IN - 0.3                                 # the bay's open end, against the case's wall
LEAVES = [(82.0, 62.0), (-14.0, -34.0)]              # its two springs: x of the root and of the free end


def bay(flexed=False):
    """The bank's own room: floor, both long walls and the end with the plug. The cover closes its back. Prints flat, without support.
    The bank slides on three runners and the lower wall. Two springs in the upper wall press on its rounded edge: down and to the front.
    `flexed` draws them where the bank holds them."""
    (x0, y0), (l, w, t), (f0, f1), k = P.BANK_AT, P.BANK_SIZE, P.BAY_D, P.BAY_WALL
    lo, hi, top, xs = y0 - P.BAY_GAP[0], y0 + w + P.BAY_GAP[1], P.D_IN - 0.2, P.CRADLE_X
    b = box(xs - k, BAY_X, lo - k, hi + k, f0, f1)
    b = b.union(box(xs - k, BAY_X, lo - k, lo, f0, top)).union(box(xs - k, BAY_X, hi, hi + k, f0, top)).union(box(xs - k, xs, lo - k, hi + k, f0, top))
    for y in RUNNERS:
        b = b.union(box(xs - 0.1, BAY_X, y - 1.25, y + 1.25, f1 - 0.1, f1 + P.BAY_RIB))
    # pillars for the cover's screws, outside the bay but part of its walls
    b = b.union(box(-64.4, -40.0, lo - k - 1.45, lo - k + 0.15, f0, top)).union(box(60.5, 68.3, 8.1, lo - k + 0.1, f0, top)).union(box(-68.3, -60.5, 8.1, lo - k + 0.15, f0, top))
    e = P.D_IN - 0.1
    for x, y in P.COVER_SCREWS:
        b = b.union(rod(x, y, f0, e, 3.9)).cut(rod(x, y, e - P.INSERT[1], e + 1, P.INSERT[0] / 2)).cut(cone(x, y, e, 2.4, P.INSERT[0] / 2))
    b = b.cut(rod(*BAY_PEG, 0, f0 + 3.4, 1.7))
    b = cradle(b)
    for x, y in P.BAY_SCREWS:
        b = b.cut(rod(x, y, 0, 60, 1.7)).cut(csk(x, y, f1, 3.2))
    # vents, in the floor and in both walls
    for i in range(17):
        x = -40.0 + 7.5 * i
        for y in ((RUNNERS[0] + RUNNERS[1]) / 2, (RUNNERS[1] + RUNNERS[2]) / 2):
            b = b.cut(rbox(x - 1.5, x + 1.5, y - 8.0, y + 8.0, f0 - 1, f1 + 0.01, 1.4))
        pil = lambda s: any(abs(x - c) < 7.0 for c, y in P.COVER_SCREWS if (y > 50) == s)
        if not pil(True) and not any(b_ - 4 < x < a_ + 4 for a_, b_ in LEAVES):
            b = b.cut(box(x - 1.5, x + 1.5, hi - 0.1, hi + k + 0.1, f1 + 3.0, f1 + 22.1))
        if not pil(False) and x > x0 + P.BUTTON[1] + 3:
            b = b.cut(box(x - 1.5, x + 1.5, lo - k - 0.1, lo + 0.1, f1 + 3.0, f1 + 22.1))
    b = b.cut(box(x0 + P.BUTTON[0], x0 + P.BUTTON[1], lo - k - 3, lo + 0.1, P.PORT_D - 10.0, 90))          # its button and display
    b = b.cut(box(x0 + P.BUTTON[0], BAY_X + 1, lo - 0.6, lo + 0.1, P.PORT_D - 7.0, P.PORT_D + 5.5))            # they do not rub on the way in
    # an easy way in, at the open end
    for y, s in ((lo, 1), (hi, -1)):
        b = b.cut(cq.Workplane("XY", origin=(0, 0, -60)).polyline([(BAY_X + 0.1, y - s * 0.9), (BAY_X + 0.1, y + s * 0.1), (BAY_X - 5.0, y + s * 0.1), (BAY_X - 5.0, y)]).close().extrude(60 - f1))
    b = b.cut(top_poly(lo, hi, [(BAY_X + 0.1, f1), (BAY_X - 5.0, f1 + P.BAY_RIB + 0.01), (BAY_X + 0.1, f1 + P.BAY_RIB + 0.01)]))
    for a, z in LEAVES:                              # each free at its bottom and at its left end
        b = b.cut(box(z - 0.8, a, hi - 0.9, hi, f0 - 1, f1 + 0.01)).cut(box(z - 0.8, z, hi - 0.9, hi + k + 1, f0 - 1, 90))
        b = b.union(box(z, a, hi, hi + k + 0.2, f0, top))
        # its nose: a slope that meets the bank's rounded edge, and a ramp towards the open end
        ea, eb = P.BANK_EDGE
        h = hi + top - (y0 + w - ea + P.BANK_D + t - eb + math.hypot(ea, eb)) + (-0.03 if flexed else P.BAY_SPRING * math.sqrt(2))
        tri = lambda q: [(hi + 0.1, -(top - q)), (hi, -(top - q)), (hi - q, -top), (hi + 0.1, -top)]
        b = b.union(cq.Workplane("YZ", origin=(z, 0, 0)).polyline(tri(h)).close().extrude(5.0))
        b = b.union(cq.Workplane("YZ", origin=(z + 5.0, 0, 0)).polyline(tri(h)).close().workplane(offset=7.0).polyline(tri(0.2)).close().loft(ruled=True))
    return b


RUNNERS = (31.0, 54.0, 75.0)


def plug_seat(t, x=0.0):
    """Lies under the USB plug and sets its height. One, two or three notches: low, normal, high."""
    w, _, ln = P.PLUG
    f = P.CRADLE_X - P.CRADLE_LIP - 0.3
    d1 = P.PORT_D - P.PLUG[1] / 2 - 0.05 + (t - P.PLUG_SEATS[1])
    b = box(f - ln + 0.6, f, P.PORT_Y - w / 2, P.PORT_Y + w / 2, d1 - t, d1)
    for i in range(1 + P.PLUG_SEATS.index(t)):
        b = b.cut(rod(f - 3.0 - 3.0 * i, P.PORT_Y - w / 2, 0, 90, 0.8))
    return b


def cradle(b):
    """Part of the bay: a block the USB-A plug lies in, behind a lip, its cable running straight out of the end. The bank stops against it.
    The plug has 0.35 of room each way across, to find the port, until its lid is tight. A fin reaches the case's left wall and takes the push."""
    y, dm = P.PORT_Y, P.PORT_D
    w, h, ln = P.PLUG
    p1 = P.BAY_D[0]
    x1 = P.CRADLE_X
    face = x1 - P.CRADLE_LIP                         # the lip's inside
    back = face - ln - 0.9                           # the wall behind the body; two thin fins on it bend if the body is longer
    x0 = back - 3.0
    top, floor = dm + h / 2 - 0.8, dm - h / 2 - 0.05 - P.PLUG_SEATS[1]
    q = box(x0, x1, y - 15.4, y + w / 2 + 2.6, p1, top)
    q = q.union(box(-59.4, x1, y, y + 15.4, p1, top))                                 # room for the upper screw, beside the ADS-B receiver
    q = q.edges("|Z").chamfer(1.0).union(box(-88.7, x0 + 1, y + w / 2 + 0.2, y + w / 2 + 2.6, p1, dm))
    q = q.cut(box(back, face, y - w / 2 - 0.35, y + w / 2 + 0.35, floor, 60))         # the body
    q = q.cut(box(face - 1, x1 + 1, y - 6.6, y + 6.6, dm - 3.0, 60))               # its metal shell, through the lip
    n = P.PLUG_NECK[0] / 2 + 0.45
    q = q.cut(box(x0 - 1, back + 1, y - n, y + n, dm - n - 0.4, 60))                        # its neck and cable, straight out
    for s in (-1, 1):
        q = q.union(box(back - 0.1, back + 0.7, y + s * 5 - P.CRADLE_FIN / 2, y + s * 5 + P.CRADLE_FIN / 2, floor - 0.1, top - 1.0))
    lead = [(y - w / 2 - 0.35, top - 0.8), (y - w / 2 - 0.85, top + 0.01), (y + w / 2 + 0.85, top + 0.01), (y + w / 2 + 0.35, top - 0.8)]
    q = q.cut(side_poly(back, face, lead))                                            # an easy way in
    for x, dy in P.CRADLE_SCREWS:
        q = q.cut(rod(x, y + dy, top - 13.0, 60, P.M3)).cut(cone(x, y + dy, top, 1.7, P.M3))
    k = P.BAY_WALL + 0.1                             # the bay's end wall opens here for the plug, and higher up for its lid
    b = b.cut(box(x1 - k, x1 + 1, y - 14.0, y + 14.0, P.BAY_D[1] + 1.0, top)).cut(box(x1 - k, x1 + 1, y - 15.8, y + 15.8, top - 0.01, 90))
    return b.union(q)


def plug_lid():
    """Locks the plug in its place: two M3 x 16, across the body's two ends. Ridges bite the body, so the bank cannot pull it out."""
    from modules import LID, LID_GAP
    y, d = P.PORT_Y, P.PORT_D + P.PLUG[1] / 2 + LID_GAP
    x1 = P.CRADLE_X - 0.3
    x0 = P.CRADLE_X - P.CRADLE_LIP - P.PLUG[2] - 0.9
    lo, hi = P.CRADLE_SCREWS[1][0] + 5.0, P.CRADLE_SCREWS[0][0] - 5.2          # where the two ears end
    b = cq.Workplane("XY", origin=(0, 0, -d - LID)).polyline([(x0, y - 15.4), (lo, y - 15.4), (lo, y - 8.6), (x1, y - 8.6), (x1, y + 15.4), (hi, y + 15.4),
                                                              (hi, y + 8.6), (x0, y + 8.6)]).close().extrude(LID)
    b = b.edges("|Z").chamfer(1.0).faces("<Z").edges().chamfer(0.8)
    for x in (-53.0, -57.4, -61.8):
        b = b.union(tooth(x, y - 6.0, y + 6.0, d, 1))
    for x, dy in P.CRADLE_SCREWS:
        b = b.cut(rod(x, y + dy, 0, 90, 1.7))
    return b


def tooth(x, y0, y1, d, side):
    """A ridge 0.6 high across the plug, on a face at depth d. side: 1 points to the front, -1 to the back."""
    pts = [(x - 0.7, d + 0.1 * side), (x - 0.7, d), (x, d - 0.6 * side), (x + 0.7, d), (x + 0.7, d + 0.1 * side)]
    return top_poly(y0, y1, pts)


def power_plug(gap):
    """Holds two female jumper wires on +5V and GND of the UART3-IN socket. They go in from the left, and the socket's own wall then shuts them in.
    A solid nose fills the TX and RX half, so nothing can touch those pins, and the pins' offset stops it going in the wrong way round."""
    (x0, x1, y0, y1), (d0, d1) = P.UART, P.UART_D
    px, (tx, rx, v5, gnd) = P.UART_X, P.UART_Y
    w, l = P.JUMPER[0] / 2, P.JUMPER[1]
    end, left = d0 + l + 0.3, px - w + 0.02                     # the housings stand a hair proud, for the tie to press on
    top = end + 2.2
    b = box(x0 + gap, x1 - gap, y0 + gap, y1 - gap, d0 + 0.2, d1 + 0.6).faces(">Z").edges().chamfer(0.4)
    b = b.union(box(left, -79.9, Y - 38.9, Y - 25.3, d1 + 0.05, top).edges("|Z and >X").fillet(1.0))
    b = b.cut(top_poly(0, 100, [(x0 - 1, d1 + 0.05), (x0 + gap, d1 + 0.05), (left, d1 + 0.05 + left - x0 - gap), (left, 30), (x0 - 1, 30)]))
    b = b.cut(box(-90, px + w + 0.08, gnd - w - 0.12, v5 + w + 0.12, 0, end))                # both housings, side by side
    b = b.cut(box(-90, px + w + 0.08, 0, v5 + w + 0.12, 0, d1 + 0.05))                       # no thin fin beside them in the socket
    for y in (v5, gnd):
        b = b.cut(box(-90, px + 0.95, y - 0.85, y + 0.85, 0, 40))                            # their wires
    for y in (tx, rx):
        b = b.cut(box(px - 0.6, px + 0.6, y - 0.6, y + 0.6, 0, d1 + 0.4))                    # room for the two unused pins
    ring = box(-95, -70, 0, 60, 18.6, 22.0).cut(box(-95, -80.7, Y - 38.2, Y - 26.0, 0, 40))  # a cable tie goes round here
    b = b.cut(ring).cut(top_poly(0, 60, [(-80.7, 18.6), (-79.8, 17.7), (-79.8, 18.7), (-80.7, 18.7)]))
    for y, up in ((v5, True), (gnd, False)):                                                 # + and - on the right
        b = b.cut(box(-80.4, -79, y - 1.0, y + 1.0, 16.2, 16.9))
        if up:
            b = b.cut(box(-80.4, -79, y - 0.35, y + 0.35, 15.55, 17.55))
    n = 1 + list(P.PLUG_FIT.values()).index(gap)
    for i in range(n):
        b = b.cut(cq.Workplane("XZ", origin=(-83.6 + 2.2 * i, Y - 25.29, -24.2)).circle(0.6).extrude(0.6))      # one dot or two
    return b


def jumpers():
    """The two housings it holds, for the fit check."""
    w, (d0, _) = P.JUMPER[0] / 2, P.UART_D
    m = (P.UART_Y[2] + P.UART_Y[3]) / 2
    return box(P.UART_X - w, P.UART_X + w, m - 2 * w, m + 2 * w, d0, d0 + P.JUMPER[1])


def socket():
    """The UART3-IN socket with its hollow and pins, for the fit check."""
    (x0, x1, y0, y1), (d0, d1) = P.UART, P.UART_D
    b = box(-86.45, -80.75, Y - 38.44, Y - 25.94, 7.7, d1).cut(box(x0, x1, y0, y1, d0, 40))
    for y in (Y - 28.64, Y - 35.74):                # two slits in its wall on the side of the case's edge
        b = b.cut(box(-90, x0 + 0.1, y - 0.5, y + 0.5, 11.0, 40))
    return b, union([box(P.UART_X - 0.35, P.UART_X + 0.35, y - 0.35, y + 0.35, d0 - 1, d0 + 4.4) for y in P.UART_Y])


def latch():
    """Hangs down over the bank's end. A half turn lets the bank out; the raised end is for a thumb."""
    y, d = P.LATCH
    x = P.W / 2 + 0.2
    b = cq.Workplane("YZ", origin=(x, y - 10.5, -d)).slot2D(33.0, 12.0, 0).extrude(3.6).faces(">X").edges().chamfer(0.9)
    b = b.union(cq.Workplane("YZ", origin=(x + 3.5, y - 22.2, -d)).slot2D(9.6, 4.4, 90).extrude(2.6).faces(">X").edges().chamfer(0.9))
    return b.cut(rod_x(x - 1, x + 9, y, d, 1.7)).cut(rod_x(x + 1.7, x + 9, y, d, 3.2))


def cover_outer():
    """Its outer layers, graphite."""
    return cover().intersect(box(-200, 200, -10, 200, P.D - P.SKIN, P.D + 1))


def cover_inner():
    """The rest of it, orange: the line round the case, the tongues and the inside."""
    return cover().intersect(box(-200, 200, -10, 200, 0, P.D - P.SKIN))


# ---- antennas ---------------------------------------------------------------------------
def ring_gps():
    """Round the GPS antenna's base. Its lip stands in the roof, so a knock on the antenna goes into the case, not into its socket."""
    x, d, (r, ro, h) = P.ANT_X, P.ANT_D, P.GPS_RING
    y0 = P.H + 0.05
    b = rod_y(x, y0, y0 + h, d, ro).faces(">Y").edges().chamfer(1.0).union(rod_y(x, P.Y1 + 0.15, y0 + 0.1, d, P.GPS_HOLE - 0.15))
    return b.cut(rod_y(x, 0, 200, d, r))


def ring_adsb():
    """Under the ADS-B antenna. Its socket's nut clamps the ring's floor; two pegs of the roof stand in it."""
    x, d, (r, h, e, q) = -P.ANT_X, P.ANT_D, P.COLLAR
    y0 = P.H + 0.05
    b = rod_y(x, y0, y0 + h, d, r).faces(">Y").edges().chamfer(1.0)
    b = b.cut(rod_y(x, y0 + 1.5, 200, d, 9.0)).cut(rod_y(x, 0, 200, d, P.SMA_HOLE / 2))
    for i in (-1, 1):
        b = b.cut(rod_y(x + i * e, y0 - 1, y0 + 1.5, d, q + 0.12))
    return b


def post_plan(y0, y1):
    """The compass post's outline from above: swept wings, a round point to the pilot."""
    d0, h, t = P.POST_WING
    edge = [(x, d0 - h + math.hypot(h, x)) for x in [-t + t * i / 10 for i in range(21)]]
    w = cq.Workplane("XZ", origin=(0, y0, 0)).moveTo(t, -P.POST_BACK).lineTo(-t, -P.POST_BACK).lineTo(edge[0][0], -edge[0][1])
    return w.spline([(x, -d) for x, d in edge[1:]], includeCurrent=True).close().extrude(-(y1 - y0))


def compass_room(gap=0.0):
    """The room inside, seen from above: its front slopes at 45 degrees, so it closes without support."""
    hw, d0, d1 = P.POST_ROOM
    g, k = gap, gap * (math.sqrt(2) - 1)
    return [(-hw + g, d1 - g), (hw - g, d1 - g), (hw - g, d0 + hw - 6.0 + g + k), (6.0 - k, d0 + g), (-6.0 + k, d0 + g), (-hw + g, d0 + hw - 6.0 + g + k)]


def lid_tab(s, gap=0.0):
    """The lid's tab in the rear face, or with `gap` the notch it fills."""
    x0, x1 = sorted((s * (18.8 - gap), s * (23.6 + gap)))
    return box(x0, x1, P.LID_SCREWS[0][1] - 2.3 - gap, P.POST_RIM + 0.1, P.POST_BACK - 2.8 - gap, P.POST_BACK)


def compass_post():
    """Swept wings on a waisted foot, for the compass. Prints on its rear, without support."""
    rim, floor, t = P.POST_RIM, P.POST_FLOOR, P.POST_WING[2]
    # from the front: foot, waist, and the underside of the wings
    side = [(16.4, P.H + 0.9), (14.0, P.H + 3.6), (12.0, P.H + 7.4), (7.8, P.H + 12.0), (7.6, P.H + 15.0), (12.0, P.H + 18.0), (18.0, P.H + 19.8), (24.0, P.H + 21.9), (t, rim - 1.2)]
    w = cq.Workplane("XY", origin=(0, 0, -P.POST_BACK)).moveTo(-16.4, P.H + 0.05).lineTo(16.4, P.H + 0.05).lineTo(*side[0]).spline(side[1:], includeCurrent=True)
    w = w.lineTo(t, rim).lineTo(-t, rim).lineTo(-t, rim - 1.2).spline([(-x, y) for x, y in reversed(side[:-1])], includeCurrent=True).close()
    b = w.extrude(P.POST_BACK).intersect(post_plan(100, 160))
    # from the side: the point sweeps out over the foot
    front = [(P.H + 1.0, 8.4), (P.H + 6.0, 10.4), (P.H + 12.0, 11.6), (P.H + 17.0, 10.4), (P.H + 21.5, 6.4), (rim - 1.8, P.POST_WING[0])]
    f = cq.Workplane("YZ", origin=(-40, 0, 0)).moveTo(P.H, -60).lineTo(P.H, -8.4).lineTo(front[0][0], -front[0][1]).spline([(y, -d) for y, d in front[1:]], includeCurrent=True)
    b = b.intersect(f.lineTo(rim, -P.POST_WING[0]).lineTo(rim, -60).close().extrude(80))
    # its stem is hollowed behind, at less than 45 degrees, so that it still prints on its rear
    b = b.cut(cq.Workplane("YZ", origin=(-40, 0, 0)).moveTo(P.H + 5.0, -P.POST_BACK).spline([(P.H + 8.6, -28.0), (P.H + 12.6, -25.6), (P.H + 16.2, -27.6), (P.H + 19.4, -P.POST_BACK)], includeCurrent=True).close().extrude(80))
    oval = cq.Workplane("XZ", origin=(0, 100, 0)).center(0, -20.0).ellipse(16.7, 11.8).extrude(-60).union(box(-16.7, 16.7, 100, 160, 20.0, 40))
    b = b.intersect(oval.union(box(-40, 40, P.H + 14.0, 160, 0, 40)))          # the foot is round in front
    b = b.cut(top_poly(floor, rim + 1, compass_room()))
    for s in (-1, 1):
        b = b.cut(lid_tab(s, 0.2))
    for x, y in P.LID_SCREWS:
        b = b.cut(rod(x, y, P.POST_BACK - 8.4, 40, P.M25))
    for x, d in P.POST_SCREWS:
        b = b.cut(rod_y(x, 0, P.H + 6.6, d, P.M3))
    # the compass lies on two rests, chip up, its plug to the right. Low stops hold it; foam under the lid presses it down
    from modules import MMC
    (x0, y0, a0), (x1, y1, a1) = MMC.span()
    back, f = P.POST_ROOM[2] + 0.1, floor - 0.1
    seat = box(x0 - 1.1, x0 + 3.4, f, y0 + 1.3, a0 - 1.6, back).union(box(x1 - 3.4, x1 + 1.6, f, y0 + 1.3, a0 - 1.6, back))
    b = b.union(seat.cut(box(x0 - 0.2, x1 + 0.25, y0, y0 + 9, a0 - 0.2, 60)))
    a, e = cq.Vector(0, P.H - 0.5, -P.POST_FOOT), cq.Vector(0, floor + 1.0, -13.6)
    way = None
    for x in (-1.6, -1.2, -0.8, -0.4, 0, 0.4, 0.8, 1.2, 1.6):                          # 9.4 x 6.2: the compass lead's plug is 6.4 across its corners
        c = cq.Workplane(obj=cq.Solid.makeCylinder(3.1, (e - a).Length, a + cq.Vector(x, 0, 0), (e - a).normalized()))
        way = c if way is None else way.union(c)
    return b.cut(way.intersect(box(-9, 9, P.H - 2, floor + 0.05, 0, 40)))


def compass_lid():
    """Closes the compass post: a crowned top, like a wing. Prints on its rear too, so the crown is smooth."""
    from modules import MMC
    rim, top, t, d0 = P.POST_RIM + 0.05, P.POST_TOP, P.POST_WING[2], P.POST_WING[0]
    crown = [(-t, rim + 0.8), (-22.0, rim + 1.5), (-10.0, top - 0.3), (0, top), (10.0, top - 0.3), (22.0, rim + 1.5), (t, rim + 0.8)]
    b = cq.Workplane("XY", origin=(0, 0, -P.POST_BACK)).moveTo(t, rim).lineTo(-t, rim).lineTo(*crown[0]).spline(crown[1:], includeCurrent=True).close().extrude(P.POST_BACK).intersect(post_plan(100, 160))
    nose = [(rim + 0.9, d0), (rim + 1.9, d0 + 4.5), (top - 0.1, d0 + 11.0), (top + 0.05, d0 + 18.0)]
    f = cq.Workplane("YZ", origin=(-40, 0, 0)).moveTo(rim - 5, -60).lineTo(rim - 5, -d0).lineTo(nose[0][0], -d0).spline([(y, -d) for y, d in nose[1:]], includeCurrent=True).lineTo(top + 0.05, -60).close().extrude(80)
    b = b.intersect(f)
    # a lip in the room's front keeps it in place; both it and the pad begin at 45 degrees, to print without support
    lip = top_poly(rim - 1.2, rim + 0.1, compass_room(0.2)).cut(top_poly(rim - 2, rim + 0.05, compass_room(1.6)))
    b = b.union(lip.intersect(side_poly(-40, 40, [(rim + 0.1, 0), (rim + 0.1, 19.6), (rim - 1.2, 18.3), (rim - 1.2, 0)])))
    (x0, y0, a0), (x1, y1, a1) = MMC.span()
    lo = y1 + 0.9                                    # over the compass's left end, with 1 mm of foam. Its socket meets the lid's foam
    b = b.union(side_poly(x0 + 0.4, x0 + 5.0, [(rim + 0.1, a0 + 0.4), (rim + 0.1, P.POST_ROOM[2] - 0.2), (lo, P.POST_ROOM[2] - 0.2 - (rim + 0.1 - lo)), (lo, a0 + 0.4)]))
    for s in (-1, 1):
        b = b.union(lid_tab(s))
    for x, y in P.LID_SCREWS:
        b = b.cut(rod(x, y, 15, 40, 1.45))
    return b.cut(box(-0.5, 0.5, top - 0.5, top + 1, 0, 40))      # a lubber line


# ---- on the desk ---------------------------------------------------------------------------------
STAND = dict(half=70.0, lean=12.0, back=58.0)


def stand():
    """Desk stand, one piece. Leans the unit back 12 degrees and holds it against a push on the glass. Not for flight."""
    t = math.tan(math.radians(STAND["lean"]))
    lo, r = -3.4, P.D + STAND["back"]               # the unit's floor rests on its rubber feet, 2.2 high
    ground = lambda d: -8.4 + (d - P.D) * t
    f = -7.0
    prof = side_poly(-STAND["half"], STAND["half"], [(ground(f), f), (3.0, f), (3.0, P.FACE - 0.7), (lo + 1.2, P.FACE - 0.7), (lo + 1.2, P.D + 0.8), (40.0, P.D + 0.8), (40.0, P.D + 5.0),
                                                     (ground(r) + 5.0, r - 5), (ground(r) + 3.0, r), (ground(r), r)])
    b = prof.edges("|X").edges("not(<Y)").chamfer(0.8)
    b = b.cut(box(P.CARD[0] - 4, 200, lo - 0.6, 20, -20, 14.0))      # fingers reach the card
    for s in (-1, 1):                               # open bays between three ribs, on a 5 mm floor
        q = sorted((s * 5.0, s * 65.0))
        b = b.cut(side_poly(*q, [(ground(P.D + 11) + 5.0, P.D + 11.0), (60.0, P.D + 11.0), (60.0, r + 5), (ground(r - 9) + 5.0, r + 5), (ground(r - 9) + 5.0, r - 9)]))
    return b


def build():
    import modules
    return {                                        # name: (shape, colour)
        "Shell": (shell(), "graphite"),
        "Shell-name": (shell_name(), "white"),
        "Shell-horizon": (shell_horizon(), "orange"),
        "Sled": (sled(modules.BOARDS), "orange"),
        "Spacers": (spacers(), "orange"),
        "Slider": (slider(), "orange"),
        "Cover-outer": (cover_outer(), "graphite"),
        "Cover-inner": (cover_inner(), "orange"),
        "Cover-horizon": (back_horizon(), "orange"),
        "Ring-GPS": (ring_gps(), "orange"),
        "Ring-ADSB": (ring_adsb(), "orange"),
        "Compass-post": (compass_post(), "graphite"),
        "Compass-lid": (compass_lid(), "orange"),
        "Bank-bay": (bay(), "orange"),
        "Plug-lid": (plug_lid(), "orange"),
        "Plug-seat": (plug_seat(P.PLUG_SEATS[1]), "orange"),
        "Power-plug": (power_plug(P.PLUG_FIT["Power-plug-1"]), "orange"),
        "Bank-latch": (latch(), "orange"),
    }


def build_names():
    return ("Shell", "Shell-name", "Shell-horizon", "Sled", "Spacers", "Slider", "Cover-outer", "Cover-inner", "Cover-horizon", "Ring-GPS", "Ring-ADSB",
            "Compass-post", "Compass-lid", "Bank-bay", "Plug-lid", "Plug-seat", "Power-plug", "Bank-latch")


def extras():
    """Printed, but not part of the assembled unit."""
    return {"Desk-stand": (stand(), "graphite"), "Spacer": (spacers(True), "orange"), "Power-plug-2": (power_plug(P.PLUG_FIT["Power-plug-2"]), "orange"),
            "Plug-seat-low": (plug_seat(P.PLUG_SEATS[0]), "orange"), "Plug-seat-high": (plug_seat(P.PLUG_SEATS[2]), "orange")}


if __name__ == "__main__":
    for name, (shape, colour) in {**build(), **extras()}.items():
        sol = shape.solids().vals()
        bb = cq.Compound.makeCompound(sol).BoundingBox()
        print(f"{name:15s} {colour:9s} solids {len(sol)} valid {all(s.isValid() for s in sol)} "
              f"{bb.xlen:.1f} x {bb.ylen:.1f} x {bb.zlen:.1f}  {sum(s.Volume() for s in sol)/1000:.1f} cm3")
