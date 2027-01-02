"""Verify VGC identity in a new Horizon application (not its other code)."""
import argparse
import json
import struct
from pathlib import Path
from artifact import symbols,digest,require,ENTRIES

VGC=Path("vgc")
APP=Path("build/core/glide/p4")
OUT=Path("build/vgc")

def verify_archive():
    record=json.loads((VGC/"evidence.json").read_text())
    h=digest((VGC/"dist/libvgc.a").read_bytes())
    require(h==record["archive_sha256"],"VGC archive mismatch")
    require(record["fresh_kernel_replay"]=="passed" and record["proof_roots"]==29,
            "Unverified component record")
    print("VGC archive matches release:",h)
    return record

def verify_image():
    record=verify_archive()
    elf=APP/"panel.ino.elf"
    fw=(APP/"panel.ino.bin").read_bytes()
    require(len(fw)>56 and fw[0]==0xe9 and struct.unpack_from("<H",fw,12)[0]==18,
            "Not an ESP32-P4 image")
    require(fw[23]==1 and bytes.fromhex(digest(fw[:-32]))==fw[-32:],"Invalid ESP app digest")
    segs=[]
    pos=24
    for _ in range(fw[1]):
        require(pos+8<=len(fw)-32,"Truncated header")
        addr,size=struct.unpack_from("<II",fw,pos)
        pos+=8
        require(pos+size<=len(fw)-32 and addr+size<=2**32,"Truncated segment")
        segs.append((addr,fw[pos:pos+size]))
        pos+=size
    rows=symbols(elf)
    entries={}
    for name,(addr,data) in rows.items():
        expect=record["regions"]["glide_"+name]
        require(data.hex()==expect["little_endian"] and digest(data)==expect["sha256"],
                f"{name}: ELF code differs from VGC release")
        found=[(a,b) for a,b in segs if addr<a+len(b) and a<addr+len(data)]
        require(len(found)==1,f"{name}: ambiguous app segment")
        a,b=found[0]
        require(a<=addr and addr+len(data)<=a+len(b) and b[addr-a:addr-a+len(data)]==data,
                f"{name}: app bytes differ from ELF")
        entries["glide_"+name]=dict(address=hex(addr),sha256=digest(data),bytes=len(data),
                                    theorem="VGC."+name+"_file")
    result=dict(target="ESP32-P4",vgc_version=record["version"],archive_sha256=record["archive_sha256"],
                elf_sha256=digest(elf.read_bytes()),app_sha256=digest(fw),
                app_bytes=len(fw),regions=entries)
    OUT.mkdir(parents=True,exist_ok=True)
    (OUT/"horizon-image.json").write_text(json.dumps(result,indent=2)+"\n")
    print(f"All {len(entries)} VGC routines match in the Horizon ELF and ESP application image")
    return result

def main():
    p=argparse.ArgumentParser()
    p.add_argument("mode",choices=["archive","image"])
    args=p.parse_args()
    if args.mode=="archive":verify_archive()
    else:verify_image()

if __name__=="__main__":
    main()
