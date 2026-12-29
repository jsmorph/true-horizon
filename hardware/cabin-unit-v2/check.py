"""Fit check: intersects every pair of parts in the assembled unit.

python check.py <mesh_dir>    writes one STL per part, parts.json, and prints the collisions.
Touching faces are fine; anything sharing more than 0.3 mm3 is reported.
CHECK=pairs, moves, tolerance or model in the environment runs one part of it, so that the four can run side by side.
"""
import itertools
import json
import os
import sys
from pathlib import Path

import manifold3d as m3
import numpy as np

import cabin
import modules
import params as P

LIMIT = 0.3
# Pairs meant to share space: a socket and its plug, a coil on its rod.
OK = [("spk_plug", "panel_spk_l"), ("Power-plug", "panel_uart3"), ("jumper_ends", "panel_uart3"), ("power_", "jumper_ends"), ("power_", "power_"), ("power_cable", "plug"), ("plug_shell", "bank"), ("gps_lead", "NEO"), ("plug", "Plug-"), ("header_plug", "panel_header"), ("panel_knob", "panel_switch"), ("lead_qt", "ISM330DHCX"), ("lead_qt", "BMP580"), ("lead_qt", "MMC5983MA"),
      ("plug", "Plug-seat"), ("Plug-lid", "plug"), ("wire_", "lead_qt"), ("wire_", "header_plug"), ("wire_gps", "gps_lead"), ("wire_adsb", "ADSBee"), ("wire_adsb_antenna", "adsb_sma"), ("wire_speaker", "spk_plug"), ("wire_speaker", "speaker")]
# Screws that cut their own thread, the one part each may bite into, and the widest that bite may be. A head never may.
BITES = {"screw_board": ("Sled", 3.1), "screw_core": ("Shell", 3.1), "screw_mastlid": ("Compass-post", 2.6), "screw_mast_": ("Compass-post", 3.1), "screw_lid": ("Bank-bay", 3.1), "screw_bay": ("Sled", 3.1)}


def ok(a, b, shared=None):
    if any((a.startswith(p) and b.startswith(q)) or (b.startswith(p) and a.startswith(q)) for p, q in OK):
        return True
    for s, t in ((a, b), (b, a)):
        for k, (part, wide) in BITES.items():
            if s.startswith(k) and t == part and shared is not None:
                q = shared.bounding_box()
                return sorted(q[i + 3] - q[i] for i in range(3))[1] <= wide
    return False


def mesh(shape):
    v, f = [], []
    n = 0
    for s in shape.solids().vals():
        a, b = s.tessellate(0.06, 0.25)
        v += [(p.x, p.y, p.z) for p in a]
        f += [(i + n, j + n, k + n) for i, j, k in b]
        n = len(v)
    return np.array(v, dtype=np.float64), np.array(f, dtype=np.uint32)


def solid(v, f):
    """A closed mesh for exact booleans. Shared edges are tessellated alike, so welding is enough."""
    for nd in (4, 3, 5):
        q, first, inv = np.unique(np.round(v, nd), axis=0, return_index=True, return_inverse=True)
        f2 = inv.reshape(-1)[f].astype(np.uint32)
        f2 = f2[(f2[:, 0] != f2[:, 1]) & (f2[:, 1] != f2[:, 2]) & (f2[:, 0] != f2[:, 2])]
        try:
            mm = m3.Mesh(q.astype(np.float32), f2)
            mm.merge()
            m = m3.Manifold(mm)
            if m.status() == m3.Error.NoError and m.volume() > 0:
                return m
        except Exception:
            pass
    return None


def write_stl(path, v, f):
    t = v[f].astype("<f4")
    n = np.cross(t[:, 1] - t[:, 0], t[:, 2] - t[:, 0])
    n /= np.linalg.norm(n, axis=1, keepdims=True) + 1e-12
    rec = np.zeros(len(t), dtype=[("n", "<f4", 3), ("v", "<f4", (3, 3)), ("a", "<u2")])
    rec["n"], rec["v"] = n, t
    with open(path, "wb") as h:
        h.write(b"\0" * 80 + np.uint32(len(t)).tobytes() + rec.tobytes())


def main(out):
    out.mkdir(parents=True, exist_ok=True)
    printed = cabin.build()
    printed["Bank-bay"] = (cabin.bay(flexed=True), printed["Bank-bay"][1])       # its springs as the bank holds them
    everything = {k: (*v, "printed") for k, v in printed.items()}
    everything.update(modules.parts())
    meta, sol, bad = {}, {}, []
    for name, (sh, col, src) in everything.items():
        v, f = mesh(sh)
        fn = name.replace("|", "__").replace(" ", "_")
        write_stl(out / (fn + ".stl"), v, f)
        meta[fn] = [col, src, [round(float(x), 2) for x in (*v.min(0), *v.max(0))]]
        s = solid(v, f)
        if s is None:
            bad.append(name)
            continue
        sol[name] = (s, v.min(0), v.max(0))
    for name, (sh, col) in cabin.extras().items():  # for the pictures only
        v, f = mesh(sh)
        write_stl(out / f"{name}.stl", v, f)
        meta[name] = [col, "extra", [round(float(x), 2) for x in (*v.min(0), *v.max(0))]]
    (out / "parts.json").write_text(json.dumps(meta, indent=0))
    part = os.environ.get("CHECK")
    if part and part != "pairs":
        return {"moves": service, "tolerance": tolerance, "model": model}[part](sol)
    n = hits = 0
    for a, b in itertools.combinations(sol, 2):
        if a.split("|")[0] == b.split("|")[0]:
            continue
        (sa, la, ha), (sb, lb, hb) = sol[a], sol[b]
        n += 1
        if np.any(la >= hb) or np.any(lb >= ha):
            continue
        i = sa ^ sb
        vol = i.volume()
        if vol <= LIMIT:
            continue
        if ok(a, b, i):
            continue
        hits += 1
        bb = i.bounding_box()
        print(f"  {a:28s} x {b:28s} {vol:8.1f} mm3  x {bb[0]:.1f}..{bb[3]:.1f}  y {bb[1]:.1f}..{bb[4]:.1f}  d {-bb[5]:.1f}..{-bb[2]:.1f}")
    for k in printed:
        c = len(printed[k][0].solids().vals())
        if c > 1 and k not in ("Shell-name", "Cover-horizon", "Spacers"):
            print("  loose pieces in", k, [tuple(round(x, 1) for x in s.Center().toTuple()) for s in printed[k][0].solids().vals()])
    print(f"{len(sol)} parts, {n} pairs, {hits} collisions, not closed: {bad}")
    gaps(sol, [(b.name + "|pcb", "Sled") for b in modules.BOARDS])
    return hits + (0 if part else service(sol) + tolerance(sol) + model(sol))


BOARD = tuple(b.name for b in modules.BOARDS)
PANEL = ("glass", "screen_back", "panel_")
SHELL = ("Shell",)
COVER = ("Cover-", "speaker")
PLUG = ("Plug-lid", "Plug-seat", "plug", "screw_lid")
BAY = PLUG + ("Bank-bay",)
LEADS = ("wire_header_ism", "wire_ism_bmp", "wire_gps", "wire_adsb")
WIRES = ("power_", "jumper_ends", "Power-plug")
SLED = ("Sled", "Spacers", "gps_lead", "header_plug", "spk_plug", "screw_board", "gps_board_sma", "lead_qt_0", "lead_qt_1", "lead_qt_2", "lead_qt_3", "screw_core") + BOARD


def slide(x, y, z, far, start=1):
    """Straight pull along (x, y, z)."""
    return [lambda m, s=s: m.translate((x * s, y * s, z * s)) for s in range(start, far + 1, 2)]


def unplug(m_up=8):
    """A plug drawn 7 long: out of its socket along the panel, then straight back."""
    up = [lambda m, s=s: m.translate((0, s, 0)) for s in range(1, m_up + 1)]
    return up + [lambda m, s=s: m.translate((0, m_up, -s)) for s in range(1, 30, 2)]


MOVES = [
    ("speaker plug out, along the panel and back", ("spk_plug",), ("Sled", "Shell", "panel_"), unplug()),
    ("cover off, straight back, antennas on", ("Cover-", "speaker"), ("Sled", "Shell", "bank", "Bank-bay", "Plug-", "plug", "screw_lid", "power_", "Power-plug", "header_plug", "gps_", "adsb_sma", "Ring-", "Slider", "screw_board", "lead_", "wire_header", "wire_ism", "wire_bmp", "wire_gps", "wire_adsb") + BOARD, slide(0, 0, -1, 40)),
    ("GPS antenna and its ring off, upwards", ("gps_helix", "Ring-GPS"), ("Shell", "Cover-", "Compass-", "gps_board_sma"), slide(0, 1, 0, 80)),
    ("bay off the sled, straight back, plug in it, cover and power plug off", BAY, ("Sled", "Shell", "header_plug", "gps_", "adsb_sma", "lead_", "wire_", "screw_board", "Slider") + BOARD, slide(0, 0, -1, 50)),
    ("sled with every board, bay and GPS antenna off", SLED, SHELL + PANEL + ("Slider", "screw_mast"), slide(0, 0, -1, 60)),
    ("receiver off the sled, straight back", ("NEO", "gps_board_sma", "gps_lead"), ("Sled", "Shell", "screw_core"), slide(0, 0, -1, 40)),
    ("panel out of the shell, straight back, switch slider off", PANEL, SHELL, slide(0, 0, -1, 40)),
    ("bank out to the right, latch turned up: every part and wire", ("bank",), ("",), slide(1, 0, 0, 175)),
    ("plug's lid and its screws off, straight back", ("Plug-lid", "screw_lid"), ("Bank-bay", "Shell", "plug", "power_") + BOARD, slide(0, 0, -1, 40)),
    ("plug and its seat out of the bay, straight back, lid off", ("plug", "Plug-seat"), ("Bank-bay", "Shell") + BOARD, slide(0, 0, -1, 40)),
    ("compass post's lid up", ("Compass-lid",), ("Compass-post", "MMC", "lead_qt_4", "wire_bmp"), slide(0, 1, 0, 15)),
    ("compass up out of its post, lead plugged in", ("MMC", "lead_qt_4"), ("Compass-post",), slide(0, 1, 0, 15)),
    ("compass lead's plug out of its socket inside the post, then up", ("lead_qt_4",), ("Compass-post",), slide(1, 0, 0, 7) + [lambda m, s=s: m.translate((7, s, 0)) for s in range(1, 12)]),
    ("switch slider out: right, then back, sled off", ("Slider",), ("Shell", "panel_"), [lambda m, s=s: m.translate((s, 0, 0)) for s in (0.5, 1, 1.5, 2, 2.5, 3, 3.5, 4.2)] + [lambda m, s=s: m.translate((4.2, 0, -s)) for s in range(1, 45, 2)]),
    ("printed power plug out, straight back", ("Power-plug", "jumper_ends"), ("Sled", "Shell", "Slider", "Bank-bay", "Plug-lid"), slide(0, 0, -1, 30)),
]


def service(sol):
    """Move each group along its real path and look for anything that catches."""
    pick = lambda names: {k: v[0] for k, v in sol.items() if k.split("|")[0].startswith(names)}
    bad = 0
    for title, move, still, way in MOVES:
        a, b, hit = pick(move), pick(still), {}
        b = {k: v for k, v in b.items() if k not in a and not (still == ("",) and k in ("Bank-latch", "screw_latch", "plug_shell"))}
        for i, f in enumerate(way):
            for ka, sa in a.items():
                m = f(sa)
                p = m.bounding_box()
                for kb, sb in b.items():
                    q = sb.bounding_box()
                    if any(p[j] >= q[j + 3] or q[j] >= p[j + 3] for j in range(3)):
                        continue
                    x = m ^ sb
                    vol = x.volume()
                    if vol > LIMIT and vol > hit.get((ka, kb), (0,))[0] and not ok(ka, kb, x):
                        hit[(ka, kb)] = (vol, i, [round(v, 1) for v in x.bounding_box()])
        print(("CATCHES " if hit else "clear   ") + title)
        for (ka, kb), (vol, i, bb) in hit.items():
            print(f"     {ka} on {kb}: {vol:.1f} mm3 at step {i} {bb}")
        bad += len(hit)
    return bad


def tolerance(sol):
    """Bought parts at the far end of what their makers or our photos allow. Prints what they would touch."""
    s = {k: v[0] for k, v in sol.items()}
    box = lambda x0, x1, y0, y1, d0, d1: m3.Manifold.cube((x1 - x0, y1 - y0, d1 - d0)).translate((x0, y0, -d1))
    g = P.GLASS
    others = [k for k in s if not k.startswith(("glass", "screen_back", "gps_helix"))]
    (bx, by), (bl, bw, bt) = P.BANK_AT, P.BANK_SIZE
    near = [k for k in s if not k.startswith(("bank", "plug_shell", "Bank-latch", "screw_latch"))]
    # the bank a little larger than measured, and as far as the bay lets it move
    grow = lambda dl, dw, dt: s["bank"].translate((-bx - bl, -by, P.BANK_D)).scale((1 + dl / bl, 1 + dw / bw, 1 + dt / bt)).translate((bx + bl, by, -P.BANK_D))
    leaf = m3.Manifold.cube((22, 12, 14)).translate((61, by + bw - 7, -P.D_IN - 1)) + m3.Manifold.cube((22, 12, 14)).translate((-35, by + bw - 7, -P.D_IN - 1))
    power = [("bank 0.3 wider and 0.3 thicker, springs aside", {"bank": grow(0, 0.3, 0.3) - leaf}, near), ("bank pushed back until it meets the cover, springs aside", {"bank": s["bank"].translate((0, 0, -0.5)) - leaf}, near)]
    free = solid(*mesh(cabin.bay()))
    v = (free ^ s["bank"]).bounding_box()
    print(f"the springs reach {-(v[2]) - -(v[5]):.2f} deep into the bank's edge when free, x {v[0]:.1f}..{v[3]:.1f}; {sum(1 for q in (free ^ s['bank']).decompose() if q.volume() > LIMIT)} places")
    y, dm, (w, h, ln) = P.PORT_Y, P.PORT_D, P.PLUG
    back = P.CRADLE_X - P.CRADLE_LIP - 0.05 - ln
    body = lambda dw, dh, dl: {"plug": box(back - dl, back + ln, y - (w + dw) / 2, y + (w + dw) / 2, dm - (h + dh) / 2, dm + (h + dh) / 2)}
    power += [("plug's body 0.25 wider", body(0.25, 0, 0), ["Bank-bay"]), ("plug's body 0.15 longer than in the photo", body(0, 0, 0.15), ["Bank-bay"])]
    long = body(0, 0, 0.6)["plug"]
    for q in (-5, 5):                                # where the two thin fins stand: they bend
        long -= box(back - 2, back + 0.5, y + q - P.CRADLE_FIN, y + q + P.CRADLE_FIN, 0, 60)
    power += [("plug's body 0.6 longer, the two fins bent", {"plug": long}, ["Bank-bay"])]
    for n, t in (("low", P.PLUG_SEATS[0]), ("high", P.PLUG_SEATS[2])):       # the port 0.4 off either way, with the seat for it
        dz = t - P.PLUG_SEATS[1]
        power += [(f"plug {dz:+.1f} in depth on the {n} seat, {dy:+.1f} across", {k: s[k].translate((0, dy, -dz)) for k in ("plug", "plug_shell")} | {"seat": solid(*mesh(cabin.plug_seat(t)))}, ["Bank-bay"]) for dy in (-0.3, 0.3)]
    n = back - P.PLUG_NECK[1]
    power += [("a cable 5 thick, straight out", {"power_cable": box(n - 6, back, y - 2.5, y + 2.5, dm - 2.5, dm + 2.5)}, ["Bank-bay", "Plug-lid"]),
              ("the white 4-pin plug in place of the printed one", {"white plug": box(-86.0, -81.2, P.YC - 38.0, P.YC - 26.4, 14.72, 19.0)}, [k for k in s if not k.startswith(("Power-plug", "power_", "jumper", "panel_uart3"))])]
    cases = power + [
        ("glass standing 0.35 further forward", {"glass": box(g[0], g[1], g[2], g[3], -0.35, 1.5)}, ["Shell"]),
        ("GPS antenna with its base 2.7 lower", {"gps_helix": s["gps_helix"].translate((0, -2.7, 0))}, ["Ring-GPS", "Shell", "Cover-inner", "Sled", "panel_pcb", "NEO-F10N GPS|pcb"]),
        ("GPS antenna with its base 4 higher", {"gps_helix": s["gps_helix"].translate((0, 4.0, 0))}, ["Ring-GPS", "Shell", "Cover-inner"]),
        ("GPS lead 1.4 thicker", {"gps_lead": s["gps_lead"].translate((0, 0, -1.4))}, ["bank", "Bank-bay"]),
        ("switch slider at OFF", {"Slider": s["Slider"].translate((0, -2 * P.SWITCH[2], 0))}, [k for k in others if k not in ("Slider", "panel_knob")]),
    ]
    # the printed stand-in for the 4-pin plug: seated, and on its way in through the sled's window
    wall, pins = (solid(*mesh(q)) for q in cabin.socket())
    s.update({"socket": wall, "socket pins": pins})
    held = solid(*mesh(cabin.jumpers()))
    room = [k for k in s if not k.startswith(("Power-plug", "power_", "jumper", "panel_uart3"))]
    for n, g in P.PLUG_FIT.items():
        one = solid(*mesh(cabin.power_plug(g)))
        cases.append((f"{n} in its socket, with its two jumpers", {n: one, "jumpers": held}, [k for k in room if k != "socket pins"]))
        cases.append((f"{n} clear of the pins", {n: one}, ["socket pins"]))
        cases += [(f"{n} {up} mm out", {n: one.translate((0, 0, -up))}, room) for up in (2, 5, 9)]
    bad = 0
    for title, move, still in cases:
        hit = [(a, k, round(v, 1), [round(q, 1) for q in (m ^ s[k]).bounding_box()]) for a, m in move.items() for k in still for v in [(m ^ s[k]).volume()] if v > LIMIT]
        print(("TOUCHES " if hit else "fits    ") + title, hit or "")
        bad += len(hit)
    return bad


def model(sol):
    """The same against Elecrow's own 3D model of the panel, when a mesh of it is at hand (not in this repository)."""
    if len(sys.argv) < 3:
        print("not tried against Elecrow's own model: give its mesh as the second argument")
        return 0
    z = np.load(sys.argv[2])
    bad, n = 0, 0
    names = [k[:-2] for k in z.files if k.endswith("|v")]
    skip = ("001_", "002_", "054_", "055_", "056_", "003_")     # glass and flat cables drawn unfolded; no camera is fitted; the board is boxed
    for k in names:
        if k.startswith(skip):
            continue
        v, f = z[k + "|v"] + np.array([0, P.YC, 0]), z[k + "|f"]
        m = solid(v, f)
        if m is None:                               # not closed: its bounding box will do
            lo, hi = v.min(0), v.max(0)
            m = m3.Manifold.cube(tuple(hi - lo)).translate(tuple(lo))
        n += 1
        for q, (s, _, _) in sol.items():
            if "MST22" in k and q == "Slider":      # the model's switch is drawn at OFF
                s = s.translate((0, -2 * P.SWITCH[2], 0))
            if q.startswith(PANEL) or q in ("spk_plug", "header_plug", "jumper_ends"):
                continue
            vol = (m ^ s).volume()
            if vol > LIMIT:
                bad += 1
                print(f"  model {k[-40:]} x {q} {vol:.1f} mm3 {[round(c, 1) for c in (m ^ s).bounding_box()]}")
    print(f"Elecrow's own model: {n} parts tried, {bad} collisions")
    return bad


PRINTED = ("Shell", "Sled", "Bank-bay", "Cover-inner", "Slider")
# what is meant to sit against, or be held by, the plastic
SEATS = [("glass", "Shell"), ("panel_pcb", "Shell"), ("screen_back", "Shell"), ("screw_", ""), ("foot_", ""), ("gps_board_sma", "Shell"), ("panel_knob", "Slider"), ("panel_switch", "Slider"), ("speaker", "Cover"), ("bank", ""), ("plug", "Plug-"), ("plug", "Plug-"), ("plug", "Bank-bay"), ("jumper_ends", "Power-plug"), ("Power-plug", "panel_uart3")]


def gaps(sol, held):
    """Distances worth knowing, then every place where a bought part comes within 0.8 mm of plastic that does not hold it."""
    def near(a, b):
        A, B = ([v[0] for k, v in sol.items() if k.startswith(q)] for q in (a, b))
        return min(x.min_gap(y, 250.0) for x in A for y in B)
    P_ = "bank"
    for a, b in (("MMC5983MA", P_), ("MMC5983MA", "speaker"), ("MMC5983MA", "panel_pcb"), ("MMC5983MA", "gps_helix"), ("gps_helix", "adsb_whip"), ("gps_helix", "Compass-post"),
                 ("NEO", "panel_uart1"), ("NEO", P_), ("screw_board_0", P_), (P_, "panel_"), ("speaker", "Power-plug"), ("speaker", "Plug-lid"), ("Plug-lid", "Cover-inner"), ("Plug-lid", "ADSBee"), ("Plug-lid", "bank"), ("power_", "Cover-inner"), ("bank", "NEO"), ("bank", "gps_lead"), ("bank", "header_plug"), ("Sled", "bank"), ("wire_", "bank"), ("wire_", "Bank-bay"), ("wire_", "Cover-inner"), ("speaker", "Bank-bay"), ("ADSBee", "power_"), ("header_plug", "Cover-inner")):
        print(f"  {a:22s} to {b:18s} {near(a, b):6.1f} mm")
    rows = []
    for k, (s, lo, hi) in sol.items():
        if k.split("|")[0] in cabin.build_names():
            continue
        for p in PRINTED:
            t, a, b = sol[p]
            if any(k.startswith(x) and p.startswith(y) for x, y in SEATS) or np.any(lo > b + 0.8) or np.any(a > hi + 0.8):
                continue
            g = s.min_gap(t, 2.0)
            if g < 0.8:
                rows.append((round(g, 2), k, p, "held" if any(k.startswith(x) and p == y for x, y in held) else ""))
    for g, k, p, h in sorted(rows):
        print(f"  under 0.8: {g:4.2f}  {k} to {p} {h}")


if __name__ == "__main__":
    sys.exit(1 if main(Path(sys.argv[1])) else 0)
