"""Writes the print files: an STL per part, one 3MF plate per colour, and the assembly STEP.

python export.py    also measures how much of each part overhangs in its print position.
"""
import math
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

import cadquery as cq
import numpy as np

import cabin
import modules
import params as P
from check import mesh, solid, write_stl

HERE = Path(__file__).resolve().parent
BED = 280.0
DOWN = {"Shell": (0, 0, 1), "Shell-name": (0, 0, 1), "Shell-horizon": (0, 0, 1), "Sled": (0, 0, 1), "Spacers": (0, 0, 1), "Slider": (1, 0, 0),
        "Cover-outer": (0, 0, -1), "Cover-inner": (0, 0, -1), "Cover-horizon": (0, 0, -1), "Spacer": (0, 0, 1), "Ring-GPS": (0, 1, 0), "Ring-ADSB": (0, -1, 0),
        "Compass-post": (0, 0, -1), "Compass-lid": (0, 0, -1), "Plug-lid": (0, 0, -1), "Bank-bay": (0, 0, 1), "Plug-seat": (0, 0, 1), "Plug-seat-low": (0, 0, 1), "Plug-seat-high": (0, 0, 1), "Bank-latch": (-1, 0, 0), "Power-plug": (0, 0, -1), "Power-plug-2": (0, 0, -1),
        "Desk-stand": (0, -math.cos(math.radians(cabin.STAND["lean"])), -math.sin(math.radians(cabin.STAND["lean"])))}
TURN = set()
# Numbered in the order to print them. plate: {part: (x, y) of its lower left corner, or None to stay in register with the part before it}
PLATES = {
    "1-Bank-bay": {"Bank-bay": (50, 100), "Plug-lid": (50, 50), "Plug-seat-low": (85, 50), "Plug-seat": (110, 50), "Plug-seat-high": (135, 50)},
    "2-Sled": {"Sled": (50, 90)},
    "3-Small-parts": {"Ring-GPS": (80, 120), "Ring-ADSB": (125, 120), "Spacer": (80, 100), "Spacer 2": (95, 100), "Spacer 3": (110, 100), "Spacer 4": (125, 100), "Slider": (140, 100),
                      "Bank-latch": (165, 100), "Compass-lid": (80, 70)},
    "4-Shell": {"Shell": (48, 90), "Shell-name": None, "Shell-horizon": None, "Compass-post": (60, 40)},
    "5-Cover": {"Cover-outer": (48, 82), "Cover-inner": None, "Cover-horizon": None},
    "6-Desk-stand": {"Desk-stand": (70, 86)},
}
CONTENT = ('<?xml version="1.0" encoding="UTF-8"?><Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
           '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
           '<Default Extension="model" ContentType="application/vnd.ms-package.3dmanufacturing-3dmodel+xml"/></Types>')
RELS = ('<?xml version="1.0" encoding="UTF-8"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
        '<Relationship Target="/3D/3dmodel.model" Id="m" Type="http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel"/></Relationships>')


def rotation(down):
    """Proper rotation that sends `down` to -z."""
    d = np.array(down, float)
    a = np.array([1.0, 0, 0]) if abs(d[0]) < .5 else np.array([0, 1.0, 0])
    z = -d
    return np.stack([a, np.cross(z, a), z])


def write_3mf(path, objs):
    cols = [P.COLORS[c].upper() + "FF" for _, c, _, _ in objs]
    x = ['<?xml version="1.0" encoding="UTF-8"?><model unit="millimeter" xml:lang="en-US" xmlns="http://schemas.microsoft.com/3dmanufacturing/core/2015/02">'
         '<metadata name="Title">True Horizon cabin unit</metadata><resources><basematerials id="1">']
    x += [f'<base name="PETG {o[1]}" displaycolor="{c}"/>' for o, c in zip(objs, cols)] + ["</basematerials>"]
    for i, (n, c, v, f) in enumerate(objs):
        x.append(f'<object id="{i+2}" type="model" name="{n}" pid="1" pindex="{i}"><mesh><vertices>')
        x += ['<vertex x="%.5f" y="%.5f" z="%.5f"/>' % tuple(p) for p in v]
        x.append("</vertices><triangles>")
        x += ['<triangle v1="%d" v2="%d" v3="%d"/>' % tuple(t) for t in f]
        x.append("</triangles></mesh></object>")
    x.append("</resources><build>" + "".join(f'<item objectid="{i+2}"/>' for i in range(len(objs))) + "</build></model>")
    with ZipFile(path, "w", ZIP_DEFLATED) as z:
        z.writestr("[Content_Types].xml", CONTENT)
        z.writestr("_rels/.rels", RELS)
        z.writestr("3D/3dmodel.model", "\n".join(x))


def main():
    pr = HERE / "print"
    pr.mkdir(exist_ok=True, parents=True)
    parts = cabin.build()
    laid, total = {}, 0
    for n, (sh, col) in {**parts, **cabin.extras()}.items():
        if n == "Spacers":
            continue
        v, f = mesh(sh)
        m = solid(v, f)
        g = m.to_mesh()
        v, f = np.array(g.vert_properties[:, :3], float), np.array(g.tri_verts)
        R = rotation(DOWN[n])
        if n in TURN:
            R = np.array([[0, -1, 0], [1, 0, 0], [0, 0, 1.0]]) @ R
        v = v @ R.T
        laid[n] = (v, f, col)
        t = v[f]
        nn = np.cross(t[:, 1] - t[:, 0], t[:, 2] - t[:, 0])
        ar = np.linalg.norm(nn, axis=1) / 2
        nz = nn[:, 2] / (2 * ar + 1e-12)
        low = v[:, 2].min()
        flat = t[:, :, 2].max(1) < low + .02
        over = ar[(nz < -np.cos(np.radians(44))) & ~flat].sum() / 100
        size = v.max(0) - v.min(0)
        vol = m.volume() / 1000
        total += vol
        write_stl(pr / f"{n}.stl", v - [*((v.max(0) + v.min(0))[:2] / 2), low], f)
        print(f"{n:15s} {col:9s} {size[0]:6.1f} x {size[1]:6.1f} x {size[2]:5.1f} mm  {vol:6.1f} cm3  on bed {ar[flat & (nz < 0)].sum()/100:6.1f} cm2  overhang {over:5.1f} cm2")
    print(f"solid volume {total:.0f} cm3")
    for name, plate in PLATES.items():
        objs, base, boxes = [], None, []
        for n, at in plate.items():
            v, f, col = laid[n[:6] if n.startswith("Spacer ") else n]
            if at is not None:
                base = np.array([*at, 0]) - v.min(0)
            v = v + base                              # marks keep their place in the part they belong to
            objs.append((n, col, v, f))
            if at is not None:
                boxes.append((n, v.min(0), v.max(0)))
        for i, (a, la, ha) in enumerate(boxes):
            assert la[:2].min() >= 4 and ha[:2].max() <= BED - 4, (a, la, ha)
            for b, lb, hb in boxes[i + 1:]:
                assert np.any(la[:2] >= hb[:2] + 4) or np.any(lb[:2] >= ha[:2] + 4), (a, b)
        write_3mf(HERE / f"Print-{name}.3mf", objs)
    asm = cq.Assembly(name="Cabin unit v2")
    hexes = {"glass": "#0a0a0c", "steel": "#9a9da1", "gold": "#d9b45a", "brass": "#c9a25a", "copper": "#c8743c", "kapton": "#a8641e", "chip": "#1a1a1c",
             "black": "#1c1c1c", "rubber": "#1a1a1b", "ribbon": "#e8e8ea", "ribbon_pull": "#d85a14", "pcb_red": "#a82020", "pcb_blue": "#1f4fa8", "pcb_black": "#1c2432", "pcb_green": "#1c7a3c",
             "pcb_white": "#d8dadc", "green": "#3a9a4a", "blue": "#2456b4", "wire_blue": "#2f7dd1", "wire_green": "#2f9e5b", "wire_yellow": "#e3b11f", "red": "#d02020", "pouch": "#b4b6ba", "sdr": "#2c3c66", "bank": "#8d8fa3", **P.COLORS}
    for n, (sh, col) in parts.items():
        asm.add(cq.Compound.makeCompound(sh.solids().vals()), name=n, color=cq.Color(hexes[col]))
    asm.export(str(HERE / "Cabin-unit-v2-case.step"))
    for n, (sh, col, src) in modules.parts().items():
        asm.add(cq.Compound.makeCompound(sh.solids().vals()), name=n.replace("|", " "), color=cq.Color(hexes[col]))
    asm.export(str(HERE / "Cabin-unit-v2.step"))


if __name__ == "__main__":
    main()
