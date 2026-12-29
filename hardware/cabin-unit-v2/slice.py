"""Slices every printed part with QIDI Studio's own engine and profiles, and prints time, filament and supports.

python slice.py [work folder] [part ...]     Windows, with QIDI Studio installed. Run export.py first.
Settings: X-Plus 3, 0.4 mm nozzle, its "0.20mm Standard" profile and Generic PETG, changed as in SET.
Each part is sliced twice, with and without automatic supports, so the difference shows what they cost.
"""
import ctypes
import glob
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
APP = Path(os.environ.get("QIDI_STUDIO", r"C:\Program Files\QIDIStudio"))
SET = {"wall_loops": "3", "sparse_infill_density": "20%", "top_shell_layers": "5", "bottom_shell_layers": "4", "brim_type": "auto_brim", "wall_generator": "arachne",
       "support_type": "normal(auto)", "support_threshold_angle": "35", "support_on_build_plate_only": "0", "bridge_no_support": "1", "max_bridge_length": "30"}


def engine(args):
    """The launcher prints nothing from a script, so call the program's library as the launcher does."""
    os.add_dll_directory(str(APP))
    os.environ["PATH"] = f"{APP};" + os.environ["PATH"]
    a = [str(APP / "qidi-studio.exe"), *args]
    f = ctypes.CDLL(str(APP / "QIDIStudio.dll")).qidistu_main
    f.restype = ctypes.c_int
    os._exit(f(len(a), (ctypes.c_wchar_p * (len(a) + 1))(*a, None)))


def profiles(work):
    """The program's own profiles, with what each inherits written out."""
    root = APP / "resources" / "profiles" / "X 3 Series"
    found = {}
    for kind in ("machine", "filament", "process"):
        for p in glob.glob(str(root / kind / "**" / "*.json"), recursive=True):
            d = json.load(open(p, encoding="utf8"))
            found[kind, d["name"]] = d

    def flat(kind, name):
        d = found[kind, name]
        out = flat(kind, d["inherits"]) if d.get("inherits") else {}
        out.update({k: v for k, v in d.items() if k != "inherits"})
        return out
    out = []
    for kind, name in (("machine", "X-Plus 3 0.4 nozzle"), ("process", "0.20mm Standard @XPlus3"), ("filament", "Generic PETG @Qidi X-Plus 3 0.4 nozzle")):
        d = flat(kind, name)
        if kind == "process":
            d.update(SET)
        p = work / f"{kind}.json"
        p.write_text(json.dumps(d))
        out.append(p)
    return out


def run(work, prof, stl, support):
    out = work / f"{stl.stem}-{'support' if support else 'plain'}"
    out.mkdir(parents=True, exist_ok=True)
    p = json.loads(prof[1].read_text())
    p["enable_support"] = "1" if support else "0"
    mine = out / "process.json"
    mine.write_text(json.dumps(p))
    r = subprocess.run([sys.executable, __file__, "--engine", "--load-settings", f"{prof[0]};{mine}", "--load-filaments", str(prof[2]), "--arrange", "1", "--orient", "0",
                        "--slice", "0", "--debug", "2", "--outputdir", str(out), str(stl)], capture_output=True, text=True, errors="replace", cwd=out)
    (out / "log.txt").write_text(r.stdout + r.stderr, errors="replace")
    d = json.loads((out / "result.json").read_text(errors="replace"))
    if d["return_code"]:
        return dict(error=d["error_string"])
    q = d["sliced_plates"][0]
    return dict(minutes=q["total_predication"] / 60, grams=sum(f["total_used_g"] for f in q["filaments"]), warn=q["warning_message"], parts=q["feature_type_times"])


def main(args):
    work = Path(args[0]).resolve() if args else HERE / "slice-out"
    work.mkdir(parents=True, exist_ok=True)
    prof = profiles(work)
    stls = sorted(p for p in (HERE / "print").glob("*.stl") if (not args[1:] or p.stem in args[1:]) and p.stem not in ("Shell-name", "Shell-horizon", "Cover-horizon"))
    with ThreadPoolExecutor(4) as ex:
        res = list(ex.map(lambda j: run(work, prof, *j), [(s, k) for s in stls for k in (False, True)]))
    total = [0, 0]
    for i, s in enumerate(stls):
        a, b = res[2 * i], res[2 * i + 1]
        if "error" in a or "error" in b:
            print(f"{s.stem:14s} {a} {b}")
            continue
        total[0] += a["minutes"]
        total[1] += a["grams"]
        print(f"{s.stem:14s} {int(a['minutes'] // 60)} h {int(a['minutes'] % 60):02d} min  {a['grams']:6.1f} g   automatic supports would add {b['grams'] - a['grams']:5.1f} g   "
              f"bridges {a['parts'].get('Bridge', 0) / 60:4.1f} min, overhanging walls {a['parts'].get('Overhang wall', 0) / 60:4.1f} min   {a['warn']}")
    print(f"together       {int(total[0] // 60)} h {int(total[0] % 60):02d} min  {total[1]:6.1f} g")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--engine"]:
        engine(sys.argv[2:])
    main(sys.argv[1:])
