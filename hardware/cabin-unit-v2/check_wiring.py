"""Compares WIRING.md with the firmware's pins: python check_wiring.py [path to CabinV2Board.h]"""
import re
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
board = Path(sys.argv[1]) if len(sys.argv) > 1 else (here / "../../firmware/libraries/CabinV2/src/CabinV2Board.h").resolve()
code, text = board.read_text(encoding="utf8"), (here / "WIRING.md").read_text(encoding="utf8")
pins = {n: int(v) for n, v in re.findall(r"\b([a-z][A-Za-z]+) = (\d+)[,;]", code)}
want = {"sda": "Sensors' data", "scl": "Sensors' clock", "gpsOut": "GPS board **RX**", "gpsIn": "GPS board **TX**",
        "adsbOut": "ADSBee **RX**", "adsbIn": "ADSBee **TX**"}
rows = [r for r in text.splitlines() if r.startswith("| IO")]
bad = 0
for name, words in want.items():
    ok = sum(r.startswith(f"| IO{pins[name]} |") and words in r for r in rows) == 1
    bad += not ok
    print("ok  " if ok else "BAD ", f"IO{pins[name]:<3}", name, "->", words)
bad += len(rows) != len(want) or len({pins[n] for n in want}) != len(want)
print("all wires match the firmware" if not bad else f"{bad} wrong")
sys.exit(bool(bad))
