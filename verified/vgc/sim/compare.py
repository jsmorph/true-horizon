"""Record same-input desktop display/margin differences against stock Horizon."""
import hashlib
import json
import struct
from pathlib import Path

ROOT=Path("build/vgc/compare")
SCENES=("fields","glide","short","map","ridge")

def read(backend):
    rows=[json.loads(s.removeprefix("COMPARE ")) for s in (ROOT/(backend+".txt")).read_text().splitlines()
          if s.startswith("COMPARE ")]
    if [r["scene"] for r in rows]!=list(SCENES):
        raise ValueError("Incomplete or reordered scenario results")
    return {r["scene"]:r for r in rows}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    stock,vgc=read("stock"),read("vgc")
    frames=[]
    for n in SCENES:
        a,b=stock[n],vgc[n]
        source=(ROOT/"stock"/(n+".rgb565")).read_bytes()
        target=(ROOT/"vgc"/(n+".rgb565")).read_bytes()
        if len(source)!=1024*600*2 or len(target)!=len(source):
            raise ValueError("Wrong framebuffer dimensions")
        count=sum(x!=y for x,y in zip(struct.iter_unpack("<H",source),struct.iter_unpack("<H",target)))
        if (a["best_airport"]!=b["best_airport"] or a["declared_margin_ft"]!=b["declared_margin_ft"]
                or not b["best_margin_ft"]<=a["best_margin_ft"] or count):
            raise ValueError(f"Changed expected same-input scenario {n}")
        frames.append(dict(scene=n,stock=a,vgc=b,margin_difference_ft=round(b["best_margin_ft"]-a["best_margin_ft"],3),
                           pixel_differences=count,total_pixels=len(source)//2,
                           stock_png_sha256=sha(ROOT/"stock-png"/(n+".png")),
                           vgc_png_sha256=sha(ROOT/"vgc-png"/(n+".png"))))
        print(f"{n}: {frames[-1]['margin_difference_ft']} ft; {count} different pixels")
    evidence=json.loads(Path("build/vgc/horizon-image.json").read_text())
    result=dict(scope="Synthetic same-input host-rendered comparison, not real-world validation or formal proof of stock Horizon",
                elf_sha256=evidence["elf_sha256"],scenes=frames)
    (ROOT/"comparison.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Five comparisons passed (identical RGB565 framebuffers; same selected field/displayed margins).")
if __name__=="__main__":main()
