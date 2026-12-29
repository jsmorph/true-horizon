"""The bench fixture: one plate behind the bare 7-inch panel that carries the sensors, the ADS-B receiver, the battery and
both antennas until the case is printed. `python fixture.py` checks it, writes the print files and draws pictures.

Two screws through the panel's top corner holes hold it; two feet rest on the panel's bottom corners. It prints flat, its
front face on the bed, with no supports. Axes as in ../params.py: x right and y up as seen from the FRONT, d behind the
glass. Heights here are from the glass's middle.
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import cadquery as cq
import numpy as np

import modules as M
import params as P
from cabin import box as _box, rod as _rod

Y = P.YC
box = lambda x0, x1, y0, y1, d0, d1: _box(x0, x1, Y + y0, Y + y1, d0, d1)
rod = lambda x, y, d0, d1, r: _rod(x, Y + y, d0, d1, r)
GAP = 10.0                                  # clears the panel's tallest socket, 8.1
F = P.PCB_D[1] + GAP                        # the plate's front face, and
R = F + 3.0                                 # its back
SENSOR, GPS = 3.0, 5.0                      # how far the boards stand off it. The GPS board goes on either way round
HOLE = (85.45, 49.0)                        # the panel's corner holes

NEO = M.Board("NEO-F10N GPS", M.BACK_UP, (51.0, Y + 7.2, R + GPS), M.BY["NEO-F10N GPS"].size, "drawing", M.BY["NEO-F10N GPS"].holes, 3,
              far=M.BY["NEO-F10N GPS"].far, colour="pcb_red")
ISM = M.Board("ISM330DHCX", M.BACK_TURN, (-40.0, Y + 33.6, R + SENSOR), (25.4, 17.78), "drawing", M.ADA2, far=M.BY["ISM330DHCX"].far)
BMP = M.Board("BMP580", M.BACK_TURN, (14.6, Y + 33.6, R + SENSOR), (25.4, 17.78), "drawing", M.ADA2, far=M.BY["BMP580"].far)
MMC_Y = 96.0                                # the compass's shelf, 44 over the panel's edge and 66 over the battery
MMC = M.Board("MMC5983MA", ((0, 0, 1), (-1, 0, 0), (0, 1, 0)), (-9.5, Y + MMC_Y + 0.3, R + 1.2), (7.62, 19.05), "drawing", far=M.MMC.far, colour="pcb_red")
BEE = (24.5, 15.5, (-66.4, 21.0))           # ADSBee 1421 devkit: size from the maker's photo, middle of its pocket
PACK, PACK_X = (100.0, 60.0, 11.0), -1.2
SPK = (-79.0, -53.0, -20.0, 11.0)           # flat place for the speaker, up to 25 x 30
SMA = (-68.4, 55.0, R + 10.5)               # ADS-B antenna's socket: x, underside of its shelf, depth
FEET = [(-HOLE[0], -HOLE[1]), (HOLE[0], -HOLE[1])]


def hull(a, ra, b, rb):
    """Two rounds joined by their tangents, as deep as the plate."""
    pts = [(x + r * np.cos(t), y + r * np.sin(t)) for (x, y), r in ((a, ra), (b, rb)) for t in np.linspace(0, 2 * np.pi, 48, endpoint=False)]
    from scipy.spatial import ConvexHull
    p = np.array(pts)
    p = p[ConvexHull(p).vertices]
    return cq.Workplane("XY", origin=(0, Y, -R)).polyline([tuple(q) for q in p]).close().extrude(R - F)


def plate():
    s = box(-80.6, 79.0, -34.0, 58.9, F, R)
    s = s.cut(box(-90, -52.5, -35, -24.0, F - 1, R + 1))                    # room for the battery's and speaker's plugs
    s = s.union(box(-90.4, 90.4, 38.0, 58.9, F, R)).union(box(78, 90.4, 0.0, 58.9, F, R))
    s = s.edges("|Z").fillet(3.0)
    s = s.union(hull((-70.0, -14.0), 7.0, FEET[0], 5.0)).union(hull((70.0, -26.0), 7.0, FEET[1], 5.0))
    s = s.union(box(-10.0, 10.0, 50.0, MMC_Y, F, R))                        # the compass's mast, stiffened by a rib
    s = s.union(box(-1.5, 1.5, 52.0, MMC_Y, R - .01, R + 5.0))
    s = s.union(box(-13.0, 13.0, MMC_Y - 3.0, MMC_Y, F, R + 11.0))
    s = s.union(box(-13.0, 13.0, MMC_Y - .01, MMC_Y + 2.0, F, R + 0.9))     # low walls round the compass, open at its socket
    s = s.union(box(-13.0, -9.9, MMC_Y - .01, MMC_Y + 1.6, F, R + 11.0))
    # boards
    for b, h in ((NEO, GPS), (ISM, SENSOR), (BMP, SENSOR)):
        r = 3.3 if b.screw >= 3 else 2.7
        for hx, hy in b.holes:
            x, y, _ = b.point(hx, hy)
            s = s.union(rod(x, y - Y, R - .01, R + h, r))
        if h == SENSOR:                                                     # the edge without screws rests on this
            lo, hi = b.span()
            s = s.union(box(lo[0] + 8, hi[0] - 8, lo[1] - Y + .4, lo[1] - Y + 2.0, R - .01, R + h))
    # the shelf the battery stands on
    for x in (-32.0, 32.0):
        s = s.union(box(x - 13, x + 13, -34.0, -30.8, R - .01, R + 9.0).edges("|X and <Z").fillet(1.2))
    # ADSBee's pocket: four corners
    (w, h, (cx, cy)) = BEE
    w, h = w + 0.8, h + 0.8
    ring = box(cx - w / 2 - 1.4, cx + w / 2 + 1.4, cy - h / 2 - 1.4, cy + h / 2 + 1.4, R - .01, R + 4.0).cut(box(cx - w / 2, cx + w / 2, cy - h / 2, cy + h / 2, R - 1, R + 9))
    s = s.union(ring.cut(box(cx - w / 2 + 4, cx + w / 2 - 4, cy - 20, cy + 20, R - 1, R + 9)).cut(box(cx - 30, cx + 30, cy - h / 2 + 3, cy + h / 2 - 3, R - 1, R + 9)))
    # ADS-B antenna's shelf and its two gussets
    x, y, dd = SMA
    s = s.union(box(x - 11, x + 11, y, y + 3.0, R - .01, R + 20.0))
    for gx in (x - 11, x + 8.6):
        g = cq.Workplane("YZ", origin=(gx, 0, 0)).polyline([(Y + y + .01, -R + .01), (Y + y + .01, -R - 19.0), (Y + y - 16.0, -R + .01)]).close().extrude(2.4)
        s = s.union(g)
    s = s.cut(cq.Workplane("XZ", origin=(x, Y + y - 1, -dd)).circle(P.SMA_HOLE / 2).extrude(-6))
    # screws: boards, then the two that hold it on, which bite in a boss
    for b in (NEO, ISM, BMP):
        for hx, hy in b.holes:
            px, py, _ = b.point(hx, hy)
            s = s.cut(rod(px, py - Y, F - 1, R + 9, P.M3 if b.screw >= 3 else P.M25))
    for k in (-1, 1):
        s = s.union(rod(k * HOLE[0], HOLE[1], R - .01, R + 3.0, 4.4)).cut(rod(k * HOLE[0], HOLE[1], F - 1, R + 9, P.M3))
    for fx, fy in FEET:                                                     # their spacers are pressed in
        s = s.cut(rod(fx, fy, F - 1, R + 1, 2.1))
    for tx, ty in ((46.0, 35.5), (-46.5, 35.5), (58.0, -27.0)):               # a cable tie holds the wires here
        for o in (-2.6, 2.6):
            s = s.cut(box(tx + o - 0.9, tx + o + 0.9, ty - 1.9, ty + 1.9, F - 1, R + 1))
    return s


def spacers():
    """Two tubes for the screws; two feet with a peg for the plate. Loose, so that the plate prints flat."""
    out = {}
    for i, k in enumerate((-1, 1)):
        out[f"Spacer-{i}"] = rod(k * HOLE[0], HOLE[1], P.PCB_D[1], F, 3.4).cut(rod(k * HOLE[0], HOLE[1], 0, 60, 1.7))
        out[f"Foot-{i}"] = rod(*FEET[i], P.PCB_D[1], F, 3.4).union(rod(*FEET[i], F - .01, R - .2, 2.0))
    return out


def bought():
    keep = {n: v for n, v in M.bought().items() if n.startswith(("panel_", "glass", "screen_back", "pack_plug", "spk_plug"))}
    for b in (NEO, ISM, BMP, MMC):
        for suf, sh, col in b.solids():
            keep[f"{b.name}|{suf}"] = (sh, col, b.src)
    l, w, t = PACK
    keep["pack"] = (box(PACK_X - l / 2, PACK_X + l / 2, -w / 2 - .5, w / 2 - .5, R + 1.0, R + 1.0 + t).edges("|X").fillet(3.0), "pouch", "estimate")
    keep["speaker"] = (box(-76.0, -56.0, -19.5, 10.5, R + 1.0, R + 6.0).edges("|Z").fillet(6.0), "chip", "estimate")
    w, h, (cx, cy) = BEE
    keep["ADSBee"] = (box(cx - w / 2, cx + w / 2, cy - h / 2, cy + h / 2, R + 3.4, R + 5.0).union(box(cx - 9, cx + 4, cy - 6, cy + 6, R + 1.0, R + 3.41)), "pcb_black", "estimate")
    keep["ADSBee_plug"] = (box(cx + 5.5, cx + 12, cy - 5.5, cy + 5.5, R + 5.01, R + 9.2), "white", "estimate")
    keep["ADSBee_pins"] = (box(cx - 9, cx - 2, cy + 1.5, cy + 6.5, R + 5.01, R + 10), "chip", "estimate")
    keep["jumpers"] = (box(-15.2, 15.2, -50.1, -44.9, 13.8, 28.0), "black", "estimate")
    ry = lambda x, y0, y1, d, r: cq.Workplane("XZ", origin=(x, Y + y0, -d)).circle(r).extrude(-(y1 - y0))
    top, ax, ad = NEO.span()[1][1] - Y, NEO.at[0] + 19.05, NEO.at[2] + 2.25
    keep["gps_sma"] = (ry(ax, top + .02, top + 6.4, ad, 3.15), "gold", "drawing")
    keep["gps_helix"] = (ry(ax, top + 6.5, top + 6.5 + P.HELIX[1], ad, P.HELIX[0] / 2).faces(">Y").edges().fillet(3.0), "rubber", "estimate")
    x, y, dd = SMA
    keep["adsb_sma"] = (ry(x, y - 12, y + 9, dd, 3.1).union(ry(x, y - 3.0, y - .02, dd, 4.6)).union(ry(x, y + 3.02, y + 5.2, dd, 4.6)), "gold", "estimate")
    keep["adsb_dipole"] = (ry(x, y + 9.02, y + 150, dd, 5.0), "rubber", "estimate")
    return keep


def main():
    parts = {"Plate": (plate(), "orange")}
    parts.update({n: (s, "graphite") for n, s in spacers().items()})
    b = bought()
    bad = 0
    for n, (s, _) in parts.items():
        assert s.val().isValid() and len(s.solids().vals()) == 1, n
        for m, (t, _, src) in b.items():
            v = s.intersect(t).val()
            v = v.Volume() if v else 0
            if v > .05:
                bad += 1
                print(f"CLASH {n} and {m}: {v:.1f} mm3")
    names = [n for n in b if not n.startswith(("panel_", "glass", "screen"))]
    for i, n in enumerate(names):
        for m in names[i + 1:]:
            if n.split("|")[0] == m.split("|")[0] or n.split("_")[0] == m.split("_")[0]:
                continue
            v = b[n][0].intersect(b[m][0]).val()
            if v and v.Volume() > .05:
                bad += 1
                print(f"CLASH {n} and {m}: {v.Volume():.1f} mm3")
    tall = max(-s.val().BoundingBox().zmin for n, (s, _, _) in b.items() if n.startswith("panel_"))
    print(f"panel's tallest part {tall:.1f}, plate from {F:.1f}: {F - tall:.1f} mm clear")
    c = lambda n: b[n][0].val().Center()
    comp = c("MMC5983MA|pcb")
    print("compass to", ", ".join(f"{n} {(c(n) - comp).Length:.0f}" for n in ("pack", "speaker", "gps_helix", "ADSBee")), "mm between middles")
    return parts, b, bad


def picture(items, path, eye, up=(0, 1, 0), size=(1500, 1100), look=None, flat=0):
    import vtk
    from cabin import cq as _  # noqa
    hexes = {"glass": "#0a0a0c", "steel": "#9a9da1", "gold": "#d9b45a", "chip": "#2a2a2e", "black": "#1c1c1c", "rubber": "#26262a", "pcb_red": "#a82020", "pcb_black": "#26324a",
             "white": "#f0f0ec", "pouch": "#b4b6ba", "orange": "#f26a1b", "graphite": "#3a3d44"}
    ren = vtk.vtkRenderer()
    ren.SetBackground(.93, .94, .95)
    for s, col in items:
        v, f = s.val().tessellate(.05, .2) if len(s.vals()) == 1 else cq.Compound.makeCompound(s.solids().vals()).tessellate(.05, .2)
        pd, pts, cells = vtk.vtkPolyData(), vtk.vtkPoints(), vtk.vtkCellArray()
        for p in v:
            pts.InsertNextPoint(p.x, p.y, p.z)
        for t in f:
            cells.InsertNextCell(3, t)
        pd.SetPoints(pts)
        pd.SetPolys(cells)
        nm = vtk.vtkPolyDataNormals()
        nm.SetInputData(pd)
        nm.SetFeatureAngle(30)
        mp = vtk.vtkPolyDataMapper()
        mp.SetInputConnection(nm.GetOutputPort())
        a = vtk.vtkActor()
        a.SetMapper(mp)
        h = hexes.get(col, "#808080")
        a.GetProperty().SetColor(*(int(h[i:i + 2], 16) / 255 for i in (1, 3, 5)))
        a.GetProperty().SetAmbient(.25)
        a.GetProperty().SetSpecular(.15)
        ren.AddActor(a)
    w = vtk.vtkRenderWindow()
    w.SetOffScreenRendering(1)
    w.SetMultiSamples(8)
    w.SetSize(*size)
    w.AddRenderer(ren)
    k = ren.GetActiveCamera()
    t = look or (0, Y + 30, -20)
    k.SetFocalPoint(*t)
    k.SetPosition(*(t[i] + eye[i] for i in range(3)))
    k.SetViewUp(*up)
    k.SetViewAngle(28)
    if flat:                                                                # straight on: half the height shown, mm
        k.ParallelProjectionOn()
        k.SetParallelScale(flat)
    ren.ResetCameraClippingRange()
    w.Render()
    g = vtk.vtkWindowToImageFilter()
    g.SetInput(w)
    o = vtk.vtkPNGWriter()
    o.SetFileName(str(path))
    o.SetInputConnection(g.GetOutputPort())
    o.Write()


if __name__ == "__main__":
    parts, b, bad = main()
    from export import mesh, solid, write_3mf, write_stl
    objs, x = [], 60
    for n, (s, col) in parts.items():
        v, f = mesh(s)
        g = solid(v, f).to_mesh()
        v, f = np.array(g.vert_properties[:, :3], float), np.array(g.tri_verts)
        if n.startswith("Foot"):
            pass                                                            # stands on its pad, the peg up
        v = v * [-1, 1, -1]                                                 # front face down
        v -= [*((v.max(0) + v.min(0))[:2] / 2), v[:, 2].min()]
        if n == "Plate":
            v += [140, 150, 0]
        else:
            v += [x, 60, 0]
            x += 20
        objs.append((n, col, v, f))
        e = v.max(0) - v.min(0)
        print(f"{n:9s} {e[0]:.1f} x {e[1]:.1f} x {e[2]:.1f} mm, {solid(v, f).volume() / 1000:.1f} cm3")
    (HERE / "print").mkdir(exist_ok=True)
    write_stl(HERE / "print" / "Bench-fixture.stl", np.concatenate([o[2] for o in objs]), np.concatenate([o[3] + sum(len(q[2]) for q in objs[:i]) for i, o in enumerate(objs)]))
    write_3mf(HERE / "Bench-fixture.3mf", objs)
    allp = [(s, c) for s, c in parts.values()] + [(s, c) for s, c, _ in b.values()]
    picture(allp, HERE / "back.png", (-150, 130, -560))
    picture([(s, c) for s, c in parts.values()], HERE / "plate.png", (-170, 200, -480), look=(0, Y + 12, -20))
    picture(allp, HERE / "side.png", (560, 60, -160), look=(0, Y + 30, -20))
    print("clashes:", bad)
