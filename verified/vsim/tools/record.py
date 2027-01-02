"""Bind the just-checked in-memory images to the redistributable files."""
from pathlib import Path
import json
import sys
import image

OUT=image.OUT
HERE=Path('vsim')
def digest(p):return image.sha(p.read_bytes())
def get(p):return json.loads((OUT/p).read_text())
def need(ok,what):
    if not ok:raise ValueError(what)

def fixture():
    # Accept just the four record types emitted for this linked test image.
    base=None
    entry=None
    eof=False
    data={}
    for line in (HERE/'dist/vsim.hex').read_text().splitlines():
        need(not eof and line.startswith(':'),'invalid HEX framing')
        rec=bytes.fromhex(line[1:])
        need(len(rec)==rec[0]+5 and sum(rec)%256==0,'HEX checksum or size')
        addr=int.from_bytes(rec[1:3],'big')
        kind=rec[3]
        payload=rec[4:-1]
        if kind==0:
            need(base is not None and addr+len(payload)<=65536,'bad address')
            for j,b in enumerate(payload,base+addr):
                need(j not in data,'overlapping HEX')
                data[j]=b
        elif kind==2:
            need(not addr and len(payload)==2,'bad segment')
            base=16*int.from_bytes(payload,'big')
        elif kind==3:
            need(not addr and len(payload)==4 and entry is None,'bad entry')
            entry=16*int.from_bytes(payload[:2],'big')+int.from_bytes(payload[2:],'big')
        elif kind==1:
            need(not addr and not payload,'bad EOF')
            eof=True
        else:raise ValueError('unexpected HEX record')
    rows=image.regions(OUT/'vsim.elf')
    want={i:v for _,pc,b,_ in rows.values() for i,v in enumerate(b,pc)}
    need(data==want and entry==rows['vsim_init'][1] and eof,'HEX differs from linked routines')
    need((OUT/'libvsim.a').read_bytes()==(HERE/'dist/libvsim.a').read_bytes(),'archive mismatch')

def replay(file,root):
    need('replaying vsim.proof.'+root+' with --fresh' in (OUT/file).read_text(),'missing fresh replay '+root)

def manifest(horizon):
    fixture()
    replay('frame-fresh.txt','Frame')
    replay('fresh.txt','Combined' if horizon else 'Audit')
    linked=get("Linked.json")
    need(linked['elf']==digest(OUT/'vsim.elf'),'changed ELF')
    need('1870 RV32 calls matched' in (OUT/'oracle.log').read_text(),'oracle incomplete')
    record=dict(version='0.1.0',target='RV32IM ILP32F, little-endian',abi=1,
        toolchain=dict(lean='4.36.0',leanexe='390be4f5d7cdc0f9cc126acb85cd29a9eaa53c34',
                       esp_gcc='14.2.0_20250730',binutils='2.43.1'),
        sha256={p:digest(HERE/p) for p in ['dist/libvsim.a','dist/vsim.hex','include/vsim.h','profile.json']},
        linked=linked,context_bytes=1432,stack_bytes=0,device_accesses=0,
        fresh_kernel_replay=['Frame','Combined' if horizon else 'Audit'],
        trace_roots=['VSIM.Module.admission','VSIM.Module.use','VSIM.silence','VSIM.no_unlock'],
        frame_roots=['VSIM.Module.protectedInit','VSIM.Module.protectedStep'],
        allowed_axioms=['propext','Classical.choice','Quot.sound'],
        negative_controls=['rejected_vsim_init','rejected_vsim_step'],oracle_calls=1870)
    if horizon:
        app=OUT/'horizon/p4'
        vgc=get('horizon-image.json')
        native=get('Horizon.json')
        need(vgc['elf_sha256']==native['elf']==get('Emulated.json')['elf']==digest(app/'panel.ino.elf'),
             'ELF changed between proof and replay')
        need(vgc['app_sha256']==digest(app/'panel.ino.bin'),'changed flash')
        for sym,item in native['regions'].items():
            need(item['sha256']==linked['regions'][sym]['sha256'],'changed VSIM implementation')
        sites=get('calls.json')
        record['horizon']=dict(mode='shadow',board='ESP32-P4',elf=native,
            app_sha256=vgc['app_sha256'],app_bytes=vgc['app_bytes'],vgc_regions=len(vgc['regions']),
            vgc_archive_sha256=vgc['archive_sha256'],direct_calls=len(sites),
            vsim_calls=sum(n.startswith('vsim_') for n,_,_ in sites.values()),simulation=get('flight.json'))
    (OUT/'evidence.json').write_text(json.dumps(record,indent=2)+'\n')
    print("Wrote",OUT/'evidence.json')

if __name__=='__main__':manifest(sys.argv[1]=='horizon')
