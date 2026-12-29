"""The assembled unit as one small file for the showcase's 3D view (web/site/model.js).

python showcase_model.py <mesh folder> <out>     the mesh folder is check.py's; the page's copy is web/data/cabin-v2.bin

Gzip of: u32 header length, the header (JSON), then for each mesh its vertices (i16 x, y, z in 0.01 mm, each the
difference from the one before) and its triangles (u16, each the highest index so far less this one: a mesh whose
vertices are numbered as they are first used is mostly small numbers, which pack well).
"""
import gzip
import json
import struct
import sys
from pathlib import Path

import numpy as np

SRC, OUT = Path(sys.argv[1]), Path(sys.argv[2])
META = json.loads((SRC / "parts.json").read_text())
# What moves together, and the names of its meshes start with. The first that fits; model.js says where each goes.
GROUPS = [
    ("lid", ("Compass-lid", "screw_mastlid")), ("compass", ("MMC",)), ("post", ("Compass-post", "screw_mast_")),
    ("gpsring", ("Ring-GPS",)), ("adsbring", ("Ring-ADSB", "adsb_sma")), ("gpsant", ("gps_helix",)), ("adsbant", ("adsb_whip",)),
    ("slider", ("Slider",)), ("shell", ("Shell", "foot_")), ("panel", ("glass", "screen_back", "panel_")),
    ("motion", ("ISM",)), ("baro", ("BMP",)), ("gps", ("NEO", "gps_board_sma")), ("adsb", ("ADSBee",)),
    ("wires", ("wire_header", "wire_ism", "wire_bmp", "wire_gps", "wire_adsb", "lead_qt", "header_plug", "gps_lead")),
    ("spkwire", ("wire_speaker", "spk_plug")), ("sledscrews", ("screw_core", "screw_board")), ("sled", ("Sled", "Spacers")),
    ("bayscrews", ("screw_bay",)), ("plug", ("Power-plug", "power_", "jumper", "plug")), ("pluglid", ("Plug-", "screw_lid")),
    ("bay", ("Bank-bay",)), ("bank", ("bank",)), ("speaker", ("speaker",)), ("latch", ("Bank-latch", "screw_latch")),
    ("coverscrews", ("screw_cover",)), ("cover", ("Cover",)),
]


def mesh(name):
    """An STL's triangles, its equal corners joined and numbered in the order they are used."""
    raw = (SRC / f"{name}.stl").read_bytes()
    t = np.frombuffer(raw, np.dtype([("n", "<f4", 3), ("v", "<f4", (3, 3)), ("a", "<u2")]), offset=84)["v"]
    q = np.rint(t.reshape(-1, 3) * 100).astype(np.int32)
    assert np.abs(q).max() < 32700, name
    points, index = np.unique(q, axis=0, return_inverse=True)
    f = index.reshape(-1, 3)
    f = f[(f[:, 0] != f[:, 1]) & (f[:, 1] != f[:, 2]) & (f[:, 0] != f[:, 2])]
    f = f[np.lexsort((f.max(1), f.min(1)))]
    used, first = np.unique(f.reshape(-1), return_index=True)
    order = used[np.argsort(first)]
    number = np.zeros(len(points), np.int64)
    number[order] = np.arange(len(order))
    return points[order], number[f]


def main():
    header, body, triangles = [], [], 0
    for name, (colour, source, _) in META.items():
        if source == "extra":
            continue
        group = next(g for g, starts in GROUPS if name.startswith(starts))
        v, f = mesh(name)
        assert len(v) < 65536, name
        flat, high, codes = f.reshape(-1), 0, np.zeros(f.size, np.uint16)
        for i, k in enumerate(flat):
            codes[i] = high - k
            high += k == high
        header.append([group, colour, len(v), len(f)])
        step = np.diff(v, axis=0, prepend=np.zeros((1, 3), v.dtype)).astype("<i2")     # Wraps, and unwraps the same.
        body += [step.T.tobytes(), codes.astype("<u2").tobytes()]
        triangles += len(f)
    head = json.dumps(header, separators=(",", ":")).encode()
    head += b" " * (-len(head) % 4)
    data = gzip.compress(struct.pack("<I", len(head)) + head + b"".join(body), 9, mtime=0)
    OUT.write_bytes(data)
    print(f"{len(header)} meshes, {triangles} triangles, {len(data) / 1000:.0f} kB")


main()
