"""Propose all direct call sites to VGC and equality of flash and ELF code."""
import json
import sys
from pathlib import Path
from artifact import symbols
sys.path.insert(0, "rv32/glide")
from calls import locate

def main():
    app=Path("build/core/glide/p4")
    out=Path("build/rv32/vgc/proof/Horizon.lean")
    rows=symbols(app/"panel.ino.elf")
    sites=locate(app,{a:n for n,(a,_) in rows.items()})
    src=["import vgc.proof.Linked", "import vgc.proof.App", "import rv32.glide.Sites",
         "namespace VGC", "open GlideRV", "set_option Elab.async false",
         "set_option maxRecDepth 50000", "set_option maxHeartbeats 6000000"]
    for n,(pc,data) in rows.items():
        src += [f"def app_{n} : List UInt8 := vgcApp% {pc} {len(data)}",
                f"theorem app_{n}_eq : app_{n} = bytes_{n} := by decide +kernel"]
    for pc,(name,_,i) in sites.items():
        if i>>32:
            src += [f"def site_{pc} : LongSite := ⟨{pc},pc_{name},vgcApp% {pc} 8,vgcElf% {pc} 8,{i>>12&1048575},{i>>52}⟩"]
        else:
            src += [f"def site_{pc} : Site := ⟨{pc},pc_{name},vgcApp% {pc} 4,vgcElf% {pc} 4,{i>>31},{i>>21&1023},{i>>20&1},{i>>12&255}⟩"]
        src += [f"theorem site_{pc}_good : site_{pc}.good = true := by decide +kernel"]
    src += ["end VGC",""]
    out.write_text("\n".join(src))
    Path("build/vgc/horizon-sites.json").write_text(json.dumps(
        [{"pc":hex(pc),"target":n,"caller":caller,"instruction":hex(i)} for pc,(n,caller,i) in sites.items()],indent=2)+"\n")
    print(f"{len(rows)} flash equality goals; {len(sites)} direct transfers")
if __name__=="__main__":
    main()
