"""Renders with Blender: blender -b -P render.py -- <mesh_dir> <screen image> <out_dir> [views] [samples] [percent]

The light and the floor are the sensor pod's (../pod-mk1b/showcase.py), so the two read as one set on the showcase."""
import json
import math
import os
import sys
from pathlib import Path

import bpy
from mathutils import Matrix, Vector

A = sys.argv[sys.argv.index("--") + 1:]
SRC, SCREEN, OUT = (Path(a).resolve() for a in A[:3])
VIEWS = A[3].split(",") if len(A) > 3 else None
SAMPLES = int(A[4]) if len(A) > 4 else 160
PERCENT = int(A[5]) if len(A) > 5 else 100
S = 0.01                                            # 1 unit is 100 mm
B2W = Matrix(((S, 0, 0, 0), (0, 0, -S, 0), (0, S, 0, 0), (0, 0, 0, 1)))     # x right, depth away, y up
META = json.loads((SRC / "parts.json").read_text())

COL = {
    "graphite": ((0.022, 0.024, 0.028), .5, 0), "stone": ((0.52, 0.51, 0.47), .5, 0), "orange": ((0.80, 0.135, 0.012), .42, 0),
    "white": ((0.85, 0.85, 0.82), .5, 0), "glass": ((0.004, 0.004, 0.005), .04, 0), "steel": ((.62, .63, .65), .28, 1),
    "gold": ((.9, .66, .25), .22, 1), "brass": ((.85, .6, .25), .25, 1), "copper": ((.85, .35, .16), .25, 1), "kapton": ((.55, .24, .02), .35, 0),
    "chip": ((.012, .012, .014), .45, 0), "black": ((.015, .015, .015), .55, 0), "rubber": ((.012, .012, .013), .6, 0),
    "pcb_red": ((.35, .015, .015), .35, 0), "pcb_blue": ((.012, .05, .28), .35, 0), "pcb_black": ((.012, .016, .03), .35, 0),
    "pcb_green": ((.01, .16, .05), .35, 0), "pcb_white": ((.7, .72, .74), .35, 0), "green": ((.05, .4, .1), .5, 0), "blue": ((.02, .1, .55), .5, 0),
    "wire_blue": ((.02, .16, .62), .45, 0), "wire_green": ((.03, .32, .09), .45, 0), "wire_yellow": ((.75, .42, .01), .45, 0), "red": ((.8, .02, .02), .3, 0), "ribbon": ((.75, .76, .78), .4, 0), "ribbon_pull": ((.6, .10, .01), .8, 0), "pouch": ((.6, .61, .63), .4, .7), "sdr": ((.05, .09, .22), .35, .8), "bank": ((.30, .31, .40), .34, .75),
}


def material(k):
    m = bpy.data.materials.get(k)
    if m:
        return m
    c, r, metal = COL[k]
    m = bpy.data.materials.new(k)
    m.use_nodes = True
    nt = m.node_tree
    b = next(n for n in nt.nodes if n.type == "BSDF_PRINCIPLED")
    b.inputs["Base Color"].default_value = (*c, 1)
    b.inputs["Roughness"].default_value = r
    b.inputs["Metallic"].default_value = metal
    if k in ("graphite", "stone", "orange"):            # 0.2 mm layer lines
        tc, w, bump = (nt.nodes.new(t) for t in ("ShaderNodeTexCoord", "ShaderNodeTexWave", "ShaderNodeBump"))
        w.bands_direction = "Z"
        w.inputs["Scale"].default_value = 1.55
        bump.inputs["Strength"].default_value = 0.10
        bump.inputs["Distance"].default_value = 0.002
        nt.links.new(tc.outputs["Object"], w.inputs["Vector"])
        nt.links.new(w.outputs["Fac"], bump.inputs["Height"])
        nt.links.new(bump.outputs["Normal"], b.inputs["Normal"])
    return m


def load(show, shift):
    for n, (col, src, bb) in META.items():
        if not show(n):
            continue
        bpy.ops.wm.stl_import(filepath=str(SRC / f"{n}.stl"))
        o = bpy.context.selected_objects[0]
        o.name = n
        o.data.materials.clear()
        if os.environ.get("LIGHT"):                 # the light case, to compare
            col = {"Shell": "stone", "Shell-name": "graphite", "Cover-outer": "stone"}.get(n, col)
        o.data.materials.append(material(col))
        o.matrix_world = B2W @ Matrix.Translation(shift(n))
        bpy.context.view_layer.objects.active = o
        bpy.ops.object.mode_set(mode="EDIT")
        bpy.ops.mesh.select_all(action="SELECT")
        bpy.ops.mesh.remove_doubles(threshold=0.0005)
        bpy.ops.object.mode_set(mode="OBJECT")
        bpy.ops.object.shade_smooth_by_angle(angle=math.radians(32))


def screen(dz):
    img = bpy.data.images.load(str(SCREEN))
    m = bpy.data.materials.new("screen")
    m.use_nodes = True
    nt = m.node_tree
    b = next(n for n in nt.nodes if n.type == "BSDF_PRINCIPLED")
    t = nt.nodes.new("ShaderNodeTexImage")
    t.image = img
    nt.links.new(t.outputs["Color"], b.inputs["Emission Color"])
    b.inputs["Emission Strength"].default_value = 1.5
    b.inputs["Base Color"].default_value = (0, 0, 0, 1)
    b.inputs["Roughness"].default_value = .06
    bpy.ops.mesh.primitive_plane_add(size=1)
    p = bpy.context.active_object
    p.matrix_world = B2W @ Matrix.Translation((0.0, 59.4, 0.03 + dz)) @ Matrix.Diagonal((154.21, 85.92, 1, 1))
    p.data.materials.append(m)


def strip(at, size, power, tgt, color):
    l = bpy.data.lights.new("a", "AREA")
    l.shape = "RECTANGLE"
    l.size, l.size_y = size
    l.energy, l.color = power, color
    o = bpy.data.objects.new("a", l)
    bpy.context.collection.objects.link(o)
    o.location = at
    o.rotation_euler = (Vector(tgt) - Vector(at)).to_track_quat("-Z", "Y").to_euler()


def studio(loc, tgt):
    """The pod's five strips, set round the camera: right of it, towards it, up."""
    f = Vector((loc[0] - tgt[0], loc[1] - tgt[1], 0)).normalized()
    r = Vector((-f.y, f.x, 0))
    at = lambda right, near, up: Vector(tgt) * Vector((1, 1, 0)) + r * right + f * near + Vector((0, 0, up))
    mid = (tgt[0], tgt[1], .7)
    strip(at(-2.2, 2.2, 5.0), (4.2, 2.0), 330, mid, (1, .92, .84))         # key
    strip(at(1.4, -4.2, 3.0), (6.0, .7), 520, mid, (.42, .72, 1))           # cold rim
    strip(at(-4.8, -1.8, 2.2), (1.1, 2.4), 210, mid, (.58, .78, 1))         # edge
    strip(at(4.8, .6, 1.5), (1.0, 2.2), 120, mid, (1, .51, .22))            # copper
    strip(at(.8, 5.6, 1.1), (4.0, .8), 95, mid, (.65, .81, 1))              # fill


def cam(loc, tgt, lens):
    c = bpy.data.cameras.new("c")
    o = bpy.data.objects.new("c", c)
    bpy.context.collection.objects.link(o)
    o.location, c.lens = loc, lens
    o.rotation_euler = (Vector(tgt) - Vector(loc)).to_track_quat("-Z", "Y").to_euler()
    bpy.context.scene.camera = o


g = lambda n, *t: n.startswith(tuple(t))
BOARDS = ("NEO", "gps_lead", "BMP", "ISM", "ADSBee", "gps_board_sma", "lead_qt_0", "lead_qt_1", "lead_qt_2", "lead_qt_3", "header_plug", "spk_plug", "bank", "plug", "Plug-", "screw_lid", "screw_bay", "power_", "jumper_ends", "Power-plug", "Bank-bay", "wire_")
MAST = ("Compass-", "MMC", "screw_mast", "lead_qt_4", "wire_bmp")
ROOF = ("Ring-", "gps_helix", "adsb_whip")
SLED = lambda n: g(n, "Sled", "Spacers", "screw_core", "screw_board", *BOARDS)
PANEL = lambda n: g(n, "glass", "screen_back", "panel_")
SHELL = lambda n: g(n, "Shell", "Slider", "foot_")
COVER = lambda n: g(n, "Cover", "screw_cover", "speaker", "Bank-latch", "screw_latch")


def explode(n):
    if SHELL(n) and not g(n, "Slider"): return (0, 0, 70)
    if g(n, *MAST): return (0, 34, 70)
    if g(n, *ROOF, "adsb_sma"): return (0, 40, 0)
    if PANEL(n) or g(n, "Slider"): return (0, 0, 20)
    if g(n, "bank"): return (150, 0, -95)
    if g(n, "Bank-bay"): return (0, 0, -95)
    if g(n, "Plug-lid", "screw_lid", "screw_bay"): return (0, 0, -135)
    if g(n, "plug", "Plug-seat", "power_", "jumper_ends", "Power-plug"): return (0, 0, -118)
    if g(n, "header_plug", "gps_lead"): return (0, 0, -78)
    if g(n, "Sled", "Spacers"): return (0, 0, -22)
    if SLED(n): return (0, 0, -50)
    if COVER(n): return (0, 0, -215)
    return (0, 0, 0)


unit = lambda n: META[n][1] != "extra"
zero = lambda n: (0, 0, 0)
open_ = lambda n: unit(n) and not COVER(n)
WIDE = (2560, 1600)     # The showcase's frame.
V = {   # name: (show, shift, camera, target, lens, screen shift or None, size)
    "01-front": (unit, zero, (-3.4, -7.4, 2.35), (0, .1, 1.04), 69, 0, WIDE),
    "02-rear": (unit, zero, (3.6, 7.2, 2.7), (0, .2, 1.04), 69, 0, WIDE),
    "03-pilot": (unit, zero, (0, -9, 1.15), (0, 0, .98), 90, 0, (1600, 1300)),
    "04-exploded": (unit, explode, (-7.4, -5.2, 4.6), (-.15, 0.3, .78), 56, 70, WIDE),
    "05-inside": (open_, zero, (1.2, 6.8, 2.7), (0, .2, .82), 72, None, WIDE),
    "07-side": (unit, zero, (-7.8, 0.2, 1.3), (0, .15, .85), 74, 0, (1300, 1300)),
    "08-left": (unit, zero, (-5.4, -3.6, 1.5), (-.4, .1, .6), 80, 0, (1600, 1200)),
    "11-bank": (unit, lambda n: (95, 0, 0) if g(n, "bank") else (0, 0, 0), (5.6, 6.6, 2.7), (.42, .3, .92), 68, None, WIDE),
    "12-plug": (lambda n: g(n, "Bank-bay", "plug", "Plug-", "power_", "jumper_ends", "Power-plug", "screw_lid", "bank"), lambda n: (45, 0, 0) if g(n, "bank") else (0, 0, -26) if g(n, "Plug-lid", "screw_lid") else (0, 0, 0),
                (-4.6, 4.9, 2.6), (-.35, .4, .56), 70, None, (1600, 1100)),
    "13-stand": (lambda n: unit(n) or n == "Desk-stand", zero, (-6.0, -5.4, 2.9), (0, .3, .95), 66, 0, (1600, 1200)),
    "14-compass": (unit, zero, (-2.9, -5.2, 2.3), (0, .15, 1.38), 120, 0, (1600, 1100)),
    "15-compass-open": (lambda n: SHELL(n) or g(n, *MAST), lambda n: (0, 26, 0) if g(n, "Compass-lid") else (0, 0, 0) if not g(n, "screw_mastlid") else (0, 0, -22), (1.9, 3.4, 3.6), (0, .2, 1.46), 92, None, WIDE),
    "20-parts": (lambda n: g(n, "Shell", "Sled", "Spacers", "Slider", "Cover", "Ring", "Compass-", "Plug-", "Bank-") and unit(n), lambda n: (0, 0, 70) if g(n, "Shell") else (0, 0, -150) if g(n, "Cover", "Bank-latch") else (0, 0, -60) if g(n, "Bank-bay", "Plug-") else (0, 24, 0) if g(n, "Compass", "Ring") else (0, 0, 0),
                 (-7.0, -5.4, 4.4), (0, .1, .66), 72, None, (1600, 1100)),
    "21-sled": (lambda n: SLED(n) and not g(n, "screw_core", "Spacers", "bank", "Bank-bay", "plug", "Plug-", "screw_lid", "screw_bay", "power_", "jumper", "Power-plug", "wire_speaker", "spk_plug"), zero, (.5, 6.2, 2.2), (0, .15, .68), 84, None, WIDE),
    "24-bay-in": (lambda n: PANEL(n) or SHELL(n) or SLED(n) and not g(n, "bank", "power_", "Power-plug", "jumper"), lambda n: (0, 0, -75) if g(n, "Bank-bay", "Plug-", "plug", "screw_lid") else (0, 0, -105) if g(n, "screw_bay") else (0, 0, 0), (3.6, 5.6, 2.8), (0, .3, .56), 64, None, (1600, 1100)),
    "22-panel-in": (lambda n: PANEL(n) or SHELL(n), lambda n: (0, 0, -70) if PANEL(n) else (0, 0, 0), (3.6, 5.6, 2.8), (0, .3, .56), 64, None, (1600, 1100)),
    "23-sled-in": (lambda n: unit(n) and (PANEL(n) or SHELL(n) or SLED(n)) and not g(n, "bank", "Bank-bay", "plug", "Plug-", "screw_lid", "screw_bay", "power_", "jumper", "Power-plug", "wire_speaker", "spk_plug"), lambda n: (0, 0, -70) if SLED(n) else (0, 0, 0), (3.6, 5.6, 2.8), (0, .3, .56), 64, None, (1600, 1100)),
}


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    for name, (show, shift, loc, tgt, lens, scr, size) in V.items():
        if VIEWS and VIEWS != ["all"] and name[:2] not in VIEWS:
            continue
        bpy.ops.wm.read_factory_settings(use_empty=True)
        sc = bpy.context.scene
        sc.render.engine = "CYCLES"
        try:
            pr = bpy.context.preferences.addons["cycles"].preferences
            pr.compute_device_type = "OPTIX"
            pr.get_devices()
            for d in pr.devices:
                d.use = True
            sc.cycles.device = "GPU"
        except Exception as e:
            print("CPU:", e)
        sc.cycles.samples, sc.cycles.use_denoising = SAMPLES, True
        sc.render.resolution_x, sc.render.resolution_y = size
        sc.render.resolution_percentage = PERCENT
        sc.view_settings.view_transform = "AgX"
        sc.view_settings.look = "AgX - Medium High Contrast"
        w = bpy.data.worlds.new("w")
        sc.world = w
        w.use_nodes = True
        bg = next(n for n in w.node_tree.nodes if n.type == "BACKGROUND")
        bg.inputs["Color"].default_value = (.23, .33, .48, 1)
        lit, ray = w.node_tree.nodes.new("ShaderNodeMath"), w.node_tree.nodes.new("ShaderNodeLightPath")
        lit.operation, lit.inputs[1].default_value = "MULTIPLY", .16    # Light on the case, dark behind it and in the glass.
        w.node_tree.links.new(ray.outputs["Is Diffuse Ray"], lit.inputs[0])
        w.node_tree.links.new(lit.outputs[0], bg.inputs["Strength"])
        load(show, shift)
        if scr is not None:
            screen(scr)
        studio(loc, tgt)
        ground = -.024 if any(k.startswith("foot_") and show(k) for k in META) else -.004
        if show("Desk-stand"):                      # lean everything back and stand it on the stand
            o = [q for q in bpy.context.scene.objects if q.type == "MESH"]
            turn = Matrix.Rotation(math.radians(-12), 4, "X")
            for q in o:
                q.matrix_world = turn @ q.matrix_world
            bpy.context.view_layer.update()
            q = next(q for q in o if q.name.startswith("Desk-stand"))
            up = -min((q.matrix_world @ v.co).z for v in q.data.vertices)
            for q in o:
                q.matrix_world = Matrix.Translation((0, 0, up)) @ q.matrix_world
            ground = 0
        bpy.ops.mesh.primitive_plane_add(size=900, location=(0, 0, ground))
        f = bpy.data.materials.new("floor")
        f.use_nodes = True
        b = next(n for n in f.node_tree.nodes if n.type == "BSDF_PRINCIPLED")
        b.inputs["Base Color"].default_value = (.013, .022, .039, 1)
        b.inputs["Roughness"].default_value = .37
        bpy.context.active_object.data.materials.append(f)
        cam(loc, tgt, lens)
        sc.render.image_settings.file_format = "JPEG"
        sc.render.image_settings.quality = 93
        sc.render.filepath = str(OUT / (name + ".jpg"))
        bpy.ops.render.render(write_still=True)


main()
