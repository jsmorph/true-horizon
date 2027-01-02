"""Lock the reference by Git blob ID. Only tactic dependencies are adapted."""
from pathlib import Path
import subprocess
import sys

PIN = "f184377aaf8ab6288cc94a53ad41b8ed9545a82e"
BLOBS = {
    "Imu/Deadline.lean": "e93371d6ebeebccaba0c691d145e19a1639d0f9e",
    "host/ubx.mjs": "3ccdf614cff16cd09c5eee8eb76d88c25b227c27",
    "host/replay.mjs": "ed85760e45e26c49b6ad05a4d38d386e465a969c",
    "host/schedule.mjs": "b5388f907b6e24b384ea3dcf8f073d8cd35ec540",
    "examples/turn.json": "d44aa4b981411ac04c0ce28b2f924f1d50021cc5"
}

def prepare(root):
    for name, expected in BLOBS.items():
        path = root / name
        if not path.is_file():
            raise SystemExit(f"Set IMU_DIR to jsmorph/imu at {PIN}, missing {name}")
        actual = subprocess.check_output(["git","hash-object","--no-filters",str(path)], text=True)
        if actual.strip() != expected:
            raise SystemExit(f"Unexpected IMU reference {name}, expected revision {PIN}")
    text = (root / "Imu/Deadline.lean").read_text()
    for old, new in [("public import Mathlib.Tactic.SplitIfs","public import Std"),
                     ("(try split_ifs)","(repeat' split)")]:
        if text.count(old) != 1:
            raise ValueError("Check the proof-only portability edits")
        text = text.replace(old,new)
    Path("build/rv32/Imu/Deadline.lean").write_text(text)

if __name__ == "__main__":
    prepare(Path(sys.argv[1]))
