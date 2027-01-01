"""Require the score proof to reject each bad image at the control lemma."""
from pathlib import Path
from runpy import run_path
from subprocess import run
from tempfile import TemporaryDirectory

# Flip one bit in C.LWSP's source offset, C.BEQZ's branch displacement,
# the low half of the ROM call target or C.SW's destination offset.
WINDOWS = [("score_path", 0x40104dc2, 78), ("score_store", 0x40104bbc, 18)]
CASES = [(0, 0, 16), (0, 2, 8), (0, 26, 1 << 22), (1, 16, 1 << 6)]


def check():
    link = run_path("rv32/link.py")
    app = link["app"]
    views = {(a, n): None for _, a, n in WINDOWS}
    link["image"](windows=views)
    source = Path("rv32/glide/Score.lean").read_text()
    claim = source[:source.index("-- Execute the projected trace")]
    line = claim[:claim.index("by decide +kernel", claim.index("theorem control"))].count("\n")+1
    with TemporaryDirectory(dir="build/rv32") as tmp:
        out = Path(tmp) / app
        out.mkdir(parents=True)
        script = Path(tmp) / "BadScore.lean"
        script.write_text(claim+"\nend GlideRV.Bridge.Glue.Score\n")
        for which, offset, mask in CASES:
            _, a, size = WINDOWS[which]
            block = views[a, size]
            byte = offset + (mask.bit_length()-1)//8
            for ext in ("elf", "bin"):
                path = app / ("panel.ino."+ext)
                image = bytearray(path.read_bytes())
                if image.count(block) != 1:
                    raise ValueError("score window is ambiguous")
                image[image.index(block)+byte] ^= mask >> (8*(byte-offset))
                (out / path.name).write_bytes(image)
            result = run(["lean", "-j2", "-s", "65536", script.name],
                         cwd=tmp, capture_output=True, text=True)
            report = result.stdout+result.stderr
            if not (result.returncode == 1 and f"BadScore.lean:{line}:" in report
                    and "Tactic `decide` proved" in report and "is false" in report):
                raise RuntimeError(f"wrong score proof outcome at {a+offset:#x}\n"+report[:900])
            print(f"Score control lemma rejected the matched mutation at {a+offset:#x}")


if __name__ == "__main__":
    check()
