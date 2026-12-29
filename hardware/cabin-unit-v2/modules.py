"""Everything the case carries: where each board sits and how tall it is.

A board is described flat, seen from its component side: x, y from its lower left corner, `far` parts rise
from that side, `near` parts hang below it. `way` says how it lies in the case.
"""
import math
from dataclasses import dataclass, field

import cadquery as cq

import params as P

T = 1.6
Y = P.YC
# rows: where the board's own x, y and up directions point, in (x, y, d)
BACK = ((1, 0, 0), (0, -1, 0), (0, 0, 1))          # flat on the sled, components to the back
BACK_TURN = ((-1, 0, 0), (0, 1, 0), (0, 0, 1))      # the same, half a turn
BACK_UP = ((0, 1, 0), (1, 0, 0), (0, 0, 1))         # a quarter turn, its x up
BACK_DOWN = ((0, -1, 0), (-1, 0, 0), (0, 0, 1))      # a quarter turn, its x down


@dataclass
class Board:
    name: str
    way: tuple
    at: tuple                       # x, y, d of the board's lowest corner, underside of its bare circuit board
    size: tuple
    src: str
    holes: list = field(default_factory=list)
    screw: float = 2.5
    far: list = field(default_factory=list)        # (x0, x1, y0, y1, height, colour)
    near: list = field(default_factory=list)
    colour: str = "pcb_black"
    t: float = T

    def point(self, x, y, z=0.0):
        """Own coordinates to case coordinates."""
        c = [(0, 0, 0), (*self.size, self.t)]
        raw = lambda q: [sum(q[i] * self.way[i][k] for i in range(3)) for k in range(3)]
        a, b = raw(c[0]), raw(c[1])
        return tuple(v + self.at[k] - min(a[k], b[k]) for k, v in enumerate(raw((x, y, z))))

    def block(self, x0, x1, y0, y1, z0, z1):
        from cabin import box
        a, b = self.point(x0, y0, z0), self.point(x1, y1, z1)
        return box(*(v for k in range(3) for v in sorted((a[k], b[k]))))

    def span(self):
        """Lowest and highest corner of the bare board."""
        a, b = self.point(0, 0, 0), self.point(*self.size, self.t)
        return tuple(min(p) for p in zip(a, b)), tuple(max(p) for p in zip(a, b))

    def solids(self):
        from cabin import rod
        pcb = self.block(0, self.size[0], 0, self.size[1], 0, self.t)
        for hx, hy in self.holes:
            x, y, _ = self.point(hx, hy)
            pcb = pcb.cut(rod(x, y, 0, 90, 1.6 if self.screw >= 3 else 1.25))
        out = [("pcb", pcb, self.colour)]
        out += [(f"far{i}", self.block(a, b, c, d, self.t, self.t + t), col) for i, (a, b, c, d, t, col) in enumerate(self.far)]
        out += [(f"near{i}", self.block(a, b, c, d, -t, 0), col) for i, (a, b, c, d, t, col) in enumerate(self.near)]
        return out


ADA2 = [(2.54, 15.24), (22.86, 15.24)]
QT = [(0.3, 5.0, 5.9, 11.9, 3.0, "white"), (20.4, 25.1, 5.9, 11.9, 3.0, "white")]
d = P.P1
# The receiver stands with its antenna socket up. From SparkFun's own board and socket models: the socket's axis is 0.65
# above the component side, its end 6.4 past the edge, and it is in the middle of that edge.
NEO_D = P.ANT_D - T - 0.65
BOARDS = [
    Board("NEO-F10N GPS", BACK_UP, (P.ANT_X - 19.05, P.Y1 - 1.35 - 50.8, NEO_D), (50.8, 38.1), "drawing",
          [(2.54, 2.54), (48.26, 2.54), (2.54, 35.56), (48.26, 35.56)], 3,
          far=[(24.6, 36.3, 11.5, 26.6, 2.4, "steel"), (-1.25, 6.1, 14.55, 23.55, 3.4, "steel"), (10.3, 15.1, 6.5, 11.3, 1.7, "steel"), (13.5, 19.5, 14.1, 24.0, 1.7, "chip")], colour="pcb_red"),
    # which way the ISM330DHCX lies is motionAxes in the firmware (CabinV2Motion.h)
    Board("ISM330DHCX", BACK_TURN, (-35.5, Y + 33.6, d + 4.0), (25.4, 17.78), "drawing", ADA2, far=QT + [(11.4, 14.0, 7.4, 10.4, 0.9, "chip")]),
    Board("BMP580", BACK_TURN, (9.0, Y + 33.6, d + 4.0), (25.4, 17.78), "drawing", ADA2, far=QT + [(11.7, 13.7, 7.9, 9.9, 0.9, "steel")]),
    # held by foam tape inside low ribs
    Board("ADSBee 1421", BACK_UP, (-77.0, Y + 5.9, d + 3.4), (24.5, 15.5), "estimate",      # its plug up, its module taped to the sled
          near=[(3.25, 16.25, 1.75, 13.75, 2.4, "steel")],
          far=[(20.0, 29.0, 4.0, 15.2, 4.2, "white"), (1.0, 5.5, 0.3, 4.0, 2.6, "gold")]),
]
BY = {b.name: b for b in BOARDS}
# The compass rides in the post on the roof, away from the bank, the speaker and the panel's coils
MMC = Board("MMC5983MA", ((0, 0, 1), (-1, 0, 0), (0, 1, 0)), P.MMC_AT, (7.62, 19.05), "drawing",
            far=[(0.9, 6.7, 0.1, 6.0, 3.0, "white"), (2.3, 5.3, 8.7, 11.7, 1.0, "chip")], colour="pcb_red")

# The panel, boxed from Elecrow's 3D model: x0, x1, y0, y1 from the glass's middle, d0, d1. check.py also tries the model itself.
PANEL = {
    "usb_uart0": (-89.45, -81.87, 6.0, 14.94, 7.7, 10.86, "steel"), "usb_otg": (-89.45, -81.87, -14.94, -6.0, 7.7, 10.86, "steel"),
    "switch": (-87.1, -80.25, 22.94, 31.94, 7.7, 10.85, "steel"), "uart3": (-86.45, -80.75, -38.44, -25.94, 7.7, 14.7, "white"),
    "socket_l": (-74.65, -69.75, 31.72, 50.0, 7.7, 12.7, "black"), "socket_r": (-59.15, -54.25, 31.72, 50.0, 7.7, 12.7, "black"),
    "uart1": (64.45, 76.45, 43.8, 50.01, 7.7, 15.8, "white"), "i2c1": (42.45, 54.45, 43.8, 50.01, 7.7, 15.8, "white"),
    "spk_l": (-76.45, -68.44, -49.91, -41.41, 7.7, 13.18, "white"), "bat": (-60.45, -52.44, -49.91, -41.41, 7.7, 13.18, "white"),
    "spk_r": (48.7, 56.71, -49.91, -41.41, 7.7, 13.18, "white"), "card": (61.0, 77.15, -49.5, -34.3, 7.7, 9.75, "steel"),
    "radio": (71.85, 88.45, 18.8, 32.0, 7.7, 10.11, "steel"), "reset": (81.95, 86.45, -38.25, -31.25, 7.7, 12.2, "black"),
    "boot": (81.95, 86.45, -23.75, -16.75, 7.7, 12.2, "black"), "mic_l": (-87.45, -82.73, 38.24, 42.0, 7.7, 8.96, "gold"), "mic_r": (82.73, 87.45, 38.24, 42.0, 7.7, 8.96, "gold"),
    "cam": (-7.8, 7.8, 40.56, 46.36, 7.7, 9.66, "white"), "touch": (-40.75, -34.15, 40.5, 45.9, 7.7, 10.6, "white"), "dsi": (-10.3, 8.3, -1.7, 3.7, 7.7, 10.8, "white"),
    "header": (-15.3, 15.3, -50.8, -44.2, 7.7, 11.2, "black"),
    "p4": (-32.0, -21.5, 11.0, 21.5, 7.7, 8.8, "chip"),
}


def bought():
    """Bought parts that are not boards: {name: (shape, colour, src)}."""
    from cabin import box, rbox, rod, rod_x, rod_y
    o = {}
    g = P.GLASS
    o["glass"] = (rbox(*g, 0.0, 1.5, 0.8), "glass", "drawing")
    o["screen_back"] = (box(*g, 1.51, P.SCREEN_BACK).union(box(*P.FLEX, g[2] - 1.2, g[2] - 0.02, 0.0, 5.9)), "steel", "drawing")
    pcb = rbox(*P.PCB, *P.PCB_D, 3.0)
    for x, y in P.PCB_HOLES:
        pcb = pcb.cut(rod(x, y, 0, 20, 1.625))
    o["panel_pcb"] = (pcb, "pcb_black", "drawing")
    for k, (x0, x1, y0, y1, a, b, col) in PANEL.items():
        q = box(x0, x1, Y + y0, Y + y1, a, b)
        if k == "header":                           # a socket: its contacts take 0.64 pins from behind
            for i in range(12):
                for s in (-1, 1):
                    q = q.cut(box(-13.97 + 2.54 * i - 0.45, -13.97 + 2.54 * i + 0.45, Y - 47.5 + s * 1.27 - 0.45, Y - 47.5 + s * 1.27 + 0.45, 8.0, 20))
        if k.startswith("usb"):
            q = q.edges("|X").fillet(1.4).cut(box(x0 - 1, x0 + 6, Y + y0 + 0.4, Y + y1 - 0.4, a + 0.4, b - 0.4))
        o["panel_" + k] = (q, col, "drawing")
    x, y, t = P.SWITCH
    o["panel_knob"] = (box(x - 0.75, x + 0.75, y + t - 0.75, y + t + 0.75, 10.86, 12.85), "black", "drawing")       # shown ON
    power_bank(o)
    gps_lead(o)
    wires(o)
    sx = -72.45
    o["spk_plug"] = (box(sx - 3.0, sx + 3.0, Y - 41.3, Y - 38.5, 8.6, 12.6), "white", "estimate")
    # two strips of pins bent to lie along the panel, with the leads on them
    o["header_plug"] = (box(-15.2, 15.2, Y - 50.5, Y - 44.0, 11.3, 17.5).union(box(-15.2, 15.2, Y - 44.1, Y - 19.0, 12.0, 19.0)), "black", "estimate")
    (sw, sh, st), (sx, sy) = P.SPK, P.SPK_AT
    o["speaker"] = (box(sx - sw / 2, sx + sw / 2, sy - sh / 2, sy + sh / 2, P.D_IN - st, P.D_IN).edges("|Z").fillet(6.0), "chip", "drawing")
    # the receiver's own socket, and the antenna screwed onto it
    gb = BY["NEO-F10N GPS"]
    top = gb.span()[1][1]
    ax, ad = P.ANT_X, P.ANT_D
    o["gps_board_sma"] = (rod_y(ax, top + 0.02, top + 6.4, ad, 3.15).union(box(ax - 3.97, ax + 3.97, top + 0.02, top + 1.2, ad - 3.97, ad + 3.97)), "gold", "drawing")
    r, hh = P.HELIX[0] / 2, P.HELIX[1]
    b0 = top + P.HELIX_GAP
    o["gps_helix"] = (rod_y(ax, b0, b0 + hh, ad, r).faces(">Y").edges().fillet(3.0).cut(rod_y(ax, 0, top + 6.5, ad, 4.0)), "rubber", "estimate")
    # ADS-B: a bulkhead socket on its own short lead, clamped in the left ring
    f = P.H + 1.55                                  # top of the ring's floor
    o["adsb_sma"] = (rod_y(-ax, f - 13.0, f + 7.0, ad, 3.1).union(rod_y(-ax, f - 5.8, f - 3.7, ad, 4.6)).union(rod_y(-ax, f + 0.05, f + 2.2, ad, 4.6)), "gold", "estimate")
    # Its shape is taken from a photo of the built unit: a round foot, then a flat blade that narrows to a rounded tip.
    side = [(5.0, 20), (6.0, 30), (6.4, 75), (6.2, 98), (3.3, 146), (2.9, 160), (2.9, 195)]
    blade = (cq.Workplane("XY", origin=(-ax, f, -ad - 3.6)).polyline([(x, y) for x, y in side] + [(-x, y) for x, y in reversed(side)]).close().extrude(7.2)
             .edges("|Z").edges(">Y").fillet(2.4).faces("<Z or >Z").edges().fillet(2.2))
    o["adsb_whip"] = (rod_y(-ax, f + 2.3, f + 22, ad, 6.2).union(blade).cut(rod_y(-ax, 0, f + 7.1, ad, 3.15)), "rubber", "estimate")
    pan = lambda x, y, face, ln, r=1.5, hr=2.8, hh=2.2: rod(x, y, face - ln, face, r).union(rod(x, y, face - 0.01, face + hh, hr))
    flat = lambda x, y, back, ln: rod(x, y, back - ln, back - 1.6, 1.5).union(cq.Workplane("XY", origin=(x, y, -back)).circle(2.75).workplane(offset=1.65).circle(1.5).loft())
    for i, (x, y) in enumerate(P.PCB_HOLES):
        o[f"screw_core_{i}"] = (pan(x, y, P.P1 - 0.98, 16), "steel", "drawing")
    for i, (x, y) in enumerate(P.COVER_SCREWS):
        o[f"screw_cover_{i}"] = (flat(x, y, P.D - 0.1, 8), "steel", "drawing")
    k = 0
    for m in BOARDS:
        for hx, hy in used(m):
            x, y, _ = m.point(hx, hy)
            f = m.span()[1][2] + 0.02
            o[f"screw_board_{k}"] = (pan(x, y, f, 8, m.screw / 2, 2.8 if m.screw >= 3 else 2.4, 3.0 if m.screw >= 3 else 2.0), "steel", "drawing")
            k += 1
    for i, (m, ends) in enumerate(((BY["ISM330DHCX"], (-7.0, 0.2)), (BY["ISM330DHCX"], (25.2, 32.4)), (BY["BMP580"], (-7.0, 0.2)), (BY["BMP580"], (25.2, 32.4)))):
        o[f"lead_qt_{i}"] = (m.block(*ends, 6.0, 11.8, T + 0.1, T + 2.9), "black", "estimate")
    o["lead_qt_4"] = (MMC.block(1.0, 6.6, -4.8, 0.0, T + 0.1, T + 2.9), "black", "estimate")
    for i, (x, dd) in enumerate(P.POST_SCREWS):
        o[f"screw_mast_{i}"] = (cq.Workplane("XZ", origin=(x, P.Y1 + 0.1, -dd)).circle(2.75).workplane(offset=-1.65).circle(1.5).loft().union(rod_y(x, P.Y1 + 1.7, P.Y1 + 8.1, dd, 1.5)), "steel", "drawing")
    for i, (x, y) in enumerate(P.LID_SCREWS):
        o[f"screw_mastlid_{i}"] = (pan(x, y, P.POST_BACK + 0.02, 8, 1.25, 2.4, 2.0), "steel", "drawing")
    for i, x in enumerate((-66.0, 66.0)):
        for j, dd in enumerate((5.0, P.D - 6.0)):
            o[f"foot_{i}{j}"] = (rod_y(x * (1.0 if j else 0.62), -2.2, -0.02, dd, 3.95), "rubber", "drawing")
    return o


LID, LID_GAP = 4.0, 0.2                  # thickness of the plug's lid, and how far its face stands off the body: ridges reach across


def power_bank(o):
    """The bank, the USB-A plug it slides onto, and its cable to two jumper ends in the panel's UART3-IN socket."""
    from cabin import box, rod, rod_x
    (x0, y0), (l, w, t), d0 = P.BANK_AT, P.BANK_SIZE, P.BANK_D
    dm, py = P.PORT_D, P.PORT_Y
    b = box(x0, x0 + l, y0, y0 + w, d0, d0 + t).edges("|Z").fillet(9.0)
    ea, eb = P.BANK_EDGE
    def rim(u0, u1, plane):                          # its outline with four shallow corners, right through
        c = cq.Workplane(plane).moveTo((u0 + u1) / 2, -(d0 + t / 2)).rect(u1 - u0 - 2 * ea, t).extrude(200, both=True)
        c = c.union(cq.Workplane(plane).moveTo((u0 + u1) / 2, -(d0 + t / 2)).rect(u1 - u0, t - 2 * eb).extrude(200, both=True))
        for u in (u0 + ea, u1 - ea):
            for d in (d0 + eb, d0 + t - eb):
                c = c.union(cq.Workplane(plane).moveTo(u, -d).ellipse(ea, eb).extrude(200, both=True))
        return c
    b = b.intersect(rim(y0, y0 + w, "YZ")).intersect(rim(x0, x0 + l, "XZ"))
    for dy, hy, hd in ((0, 6.8, 2.95), (19.8, 4.8, 1.9), (-19.8, 4.8, 1.9)):
        b = b.cut(box(x0 - 1, x0 + 13.0, py + dy - hy, py + dy + hy, dm - hd, dm + hd))
    o["bank"] = (b, "bank", "estimate")
    o["bank_display"] = (box(x0 + 15.5, x0 + 29, y0 - 0.1, y0 - 0.01, dm - 5, dm + 3), "glass", "estimate")
    o["bank_button"] = (box(x0 + 35, x0 + 47, y0 - 0.1, y0 - 0.01, dm - 6, dm + 4), "steel", "estimate")
    w, h, ln = P.PLUG
    face = P.CRADLE_X - P.CRADLE_LIP - 0.05                    # the body's front, against the holder's lip
    back = face - ln
    o["plug"] = (box(back, face, py - w / 2, py + w / 2, dm - h / 2, dm + h / 2).edges("|X").fillet(1.2)
                 .union(rod_x(back - P.PLUG_NECK[1], back + 0.1, py, dm, P.PLUG_NECK[0] / 2)), "black", "measured")
    o["plug_shell"] = (box(face + 0.01, face + P.PLUG_OUT, py - 6.0, py + 6.0, dm - 2.25, dm + 2.25), "steel", "drawing")
    top = dm + h / 2 + LID_GAP + LID + 0.02
    for i, (x, dy) in enumerate(P.CRADLE_SCREWS):
        o[f"screw_lid_{i}"] = (rod(x, py + dy, top - 16, top, 1.5).union(rod(x, py + dy, top - 0.01, top + 2.2, 2.8)), "steel", "drawing")
    end = back - P.PLUG_NECK[1]
    split = (-83.4, 39.0, 36.0 + P.GAP)
    o["power_cable"] = (tube([(end, py, dm), (-76.0, py, dm), (-80.0, 53.0, dm), (-82.6, 49.0, dm - 1.5), (-83.4, 44.0, dm - 3.5), split], P.PLUG_CABLE / 2), "black", "estimate")
    for name, y, col in (("power_wire_5v", P.UART_Y[2], "red"), ("power_wire_gnd", P.UART_Y[3], "chip")):
        o[name] = (tube([split, (P.UART_X, 33.0, 32.5 + P.GAP), (P.UART_X, y + 2.0, 30.5 + P.GAP), (P.UART_X, y, 28.0 + P.GAP), (P.UART_X, y, P.UART_D[0] + P.JUMPER[1] + 0.05)], 0.75), col, "estimate")
    from cabin import jumpers
    o["jumper_ends"] = (jumpers(), "black", "estimate")
    for i, (x, y) in enumerate(P.BAY_SCREWS):
        back = P.BAY_D[1] - 0.05
        o[f"screw_bay_{i}"] = (rod(x, y, back - 8, back - 1.6, 1.5).union(cq.Workplane("XY", origin=(x, y, -back)).circle(2.75).workplane(offset=1.65).circle(1.5).loft()), "steel", "drawing")
    ly, ld = P.LATCH
    lx = P.W / 2 + 1.92
    o["screw_latch"] = (rod_x(lx, lx + 2.2, ly, ld, 2.8).union(rod_x(lx - 10, lx + 0.01, ly, ld, 1.5)), "steel", "drawing")


def gps_lead(o):
    """The GPS board's four pins, bent flat over its near edge, in the sleeve that holds their wires. Sizes from a photo; its thickness is a guess."""
    from cabin import box
    (x0, y0, _), (_, _, top) = BY["NEO-F10N GPS"].span()
    y = y0 + 13.0, y0 + 27.0
    o["gps_lead"] = (box(x0 - 20.0, x0 - 0.02, *y, top - 1.5, top + 4.2).union(box(x0 - 0.03, x0 + 0.9, *y, top + 0.02, top + 4.2)), "black", "estimate")


def wires(o):
    """Every lead inside, along the way it is tied. In front of the bay's floor, or left of the bay. Thickness of the bundles is a guess."""
    for name, r, col, pts in WIRES:
        o["wire_" + name] = (tube(pts, r), col, "estimate")


G = P.GAP
Q = (Y + 33.6 + 8.9, 20.5 + G)                           # y and d of the QT plugs
WIRES = [                                                # name, radius, colour, points (x, y, d)
    ("header_ism", 1.5, "wire_blue", [(-6, 39.5, 17.3), (-7, 43, 19.4), (-10, 52, 15.5 + G), (-37, 70, 15.5 + G), (-49, 78, 15.5 + G), (-49, 94, 17 + G), (-47, 100.5, 19.5 + G), (-42.6, *Q)]),
    ("ism_bmp", 1.5, "wire_blue", [(-3.0, *Q), (-1.2, 98, 20 + G), (-4.5, 84, 18 + G), (-2.5, 76, 17 + G), (2.0, 76, 17 + G), (4.0, 84, 18 + G), (0.2, 97, 18 + G), (1.9, *Q)]),
    ("bmp_compass", 1.2, "wire_blue", [(41.5, *Q), (45.4, 104.5, 19.5 + G), (45.6, 109.5, 17.6 + G), (43.5, 112.25, 19.5 + G), (40, 112.25, 20.3 + G), (4.0, 112.25, 20.0 + G), (0.6, 112.4, 17.6 + G), (0, 115, 16.2 + G), (0, 134.5, 14.0), (1.2, 138.6, 12.6), (4.0, 140.6, 12.4), (8.5, 141.1, 14.2), (12.2, 141.1, 18.4), (11.6, 141.1, 22.4), (9.4, 141.1, 24.1), (7.2, 141.1, 24.3)]),
    ("gps", 1.6, "wire_green", [(29.3, 80.4, 20.6 + G), (25.5, 79, 19 + G), (18.0, 68, 16 + G), (17.0, 60, 15.5 + G), (8.0, 46, 15.5 + G), (7.0, 43, 19.4), (6.0, 39.5, 17.3)]),
    ("adsb", 1.6, "wire_yellow", [(-67.4, 94.5, 20.5 + G), (-67.0, 98.5, 20 + G), (-60.0, 100.5, 19 + G), (-54.0, 95.0, 17.5 + G), (-54.0, 72.0, 15.6 + G), (-24.0, 57.0, 15.6 + G), (-13.0, 46, 15.6 + G), (-12.0, 43, 19.5), (-11.0, 39.5, 17.3)]),
    ("adsb_antenna", 0.9, "chip", [(-P.ANT_X, P.H - 11.5, P.ANT_D), (-74.0, 100.0, 19.5 + G), (-82.0, 91.0, 19.0 + G), (-84.0, 75.0, 19.0 + G), (-80.5, 63.5, 20.0 + G), (-76.0, 63.6, 21.8 + G), (-74.8, 68.0, 22.1 + G)]),
    ("speaker", 1.2, "red", [(-72.45, Y - 39.9, 12.7), (-72.45, Y - 39.9, 32.0 + G), (-70.0, 22.9, 43.0 + G)]),
]


def used(m):
    """The board's holes that get a screw. The receiver's upper two are over the panel's I2C1 socket and corner screw."""
    if m.name.startswith("NEO"):
        return [h for h in m.holes if m.point(*h)[1] < Y + 30]
    return m.holes


def tube(pts, r):
    """A lead through the points, for the pictures and the fit check."""
    from cabin import cq
    out = None
    for a, b in zip(pts, pts[1:]):
        a, b = cq.Vector(a[0], a[1], -a[2]), cq.Vector(b[0], b[1], -b[2])
        c = cq.Workplane(obj=cq.Solid.makeCylinder(r, (b - a).Length, a, (b - a).normalized()))
        c = c.union(cq.Workplane("XY", origin=b.toTuple()).sphere(r))
        out = c if out is None else out.union(c)
    return out


def parts():
    out = {}
    for b in BOARDS + [MMC]:
        for suf, sh, col in b.solids():
            out[f"{b.name}|{suf}"] = (sh, col, b.src)
    out.update(bought())
    return out
