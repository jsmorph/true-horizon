"""Re-instantiate both components at the addresses in this build."""
from pathlib import Path
import sys,json
sys.path[:0]=['vgc/tools','vsim/tools','rv32/glide']
import artifact, horizon_image, image
from calls import locate

app=Path("build/vsim/horizon/p4")
elf=app/"panel.ino.elf"
horizon_image.APP=app
horizon_image.OUT=image.OUT
horizon_image.verify_image()
image.goals(elf,"Horizon",True)
artifact.goals(elf,image.ROOT/"Vgc.lean")
rows=artifact.symbols(elf)
targets={a:"glide_"+n for n,(a,b) in rows.items()}
targets.update({a:n for n,(_,a,b,off) in image.regions(elf).items()})
if len(targets)!=31:raise ValueError("component address collision")
sites=locate(app,targets)
src=["import vsim.proof.Vgc", "import vsim.proof.Horizon", "import rv32.glide.Sites",
     "open GlideRV", "namespace VSIM.Calls", "set_option Elab.async false",
     "set_option maxRecDepth 50000", "set_option maxHeartbeats 6000000"]
for n,(pc,b) in rows.items():
    src.append(f"theorem flash_{n} : (vgcApp% {pc} {len(b)}) = VGC.bytes_{n} := by decide +kernel")
byname={v:k for k,v in targets.items()}
for pc,(n,_,i) in sites.items():
    a=byname[n]
    if i>>32:
        src.append(f"def call_{pc} : LongSite := ⟨{pc},{a},vgcApp% {pc} 8,vgcElf% {pc} 8,{i>>12&1048575},{i>>52}⟩")
    else:
        src.append(f"def call_{pc} : Site := ⟨{pc},{a},vgcApp% {pc} 4,vgcElf% {pc} 4,{i>>31},{i>>21&1023},{i>>20&1},{i>>12&255}⟩")
    src.append(f"theorem call_{pc}_good : call_{pc}.good = true := by decide +kernel")
src+=["end VSIM.Calls",""]
(image.ROOT/"Calls.lean").write_text("\n".join(src))
(image.OUT/"calls.json").write_text(json.dumps(sites,indent=2)+"\n")
print(len(sites),"direct transfers to",len(targets),"targets")
