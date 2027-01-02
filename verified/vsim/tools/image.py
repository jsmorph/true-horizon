"""Propose ELF symbol intervals. Lean reads the instruction bytes independently."""
from pathlib import Path
import json,struct,sys,subprocess,re,hashlib
ROOT=Path('build/rv32/vsim/proof')
OUT=Path('build/vsim')
def sha(b):return hashlib.sha256(b).hexdigest()
def regions(path, expected=None):
    b=Path(path).read_bytes()
    if b[:7]!=b'\x7fELF\x01\x01\x01' or struct.unpack_from('<HH',b,16)!=(2,243) or struct.unpack_from('<I',b,36)[0]&6!=2:
        raise ValueError('expected little-endian RV32 ILP32F')
    count=struct.unpack_from('<H',b,44)[0]
    off=struct.unpack_from('<I',b,28)[0]
    seg=[]
    for j in range(count):
        kind,pos,addr,_,n,mem,flags,_=struct.unpack_from('<8I',b,off+32*j)
        if kind==1 and flags&1:
            if n>mem or pos+n>len(b):raise ValueError('invalid executable segment')
            seg.append((addr,b[pos:pos+n],pos))
    entries={}
    for line in subprocess.check_output(['riscv32-esp-elf-readelf','-sW',str(path)],text=True).splitlines():
        fields=line.split()
        if len(fields)!=8 or not fields[7].startswith('vsim_'):continue
        _,base,size,typ,scope,_,idx,name=fields
        a,n=int(base,16),int(size,0)
        if name in entries or typ!='FUNC' or scope!='GLOBAL' or not idx.isdigit() or not n or n%4 or a%4:raise ValueError(line)
        [(v,data,offset)]=[(v,data,offset) for v,data,offset in seg if v<a+n and a<v+len(data)]
        if not v<=a<=a+n<=v+len(data):raise ValueError(name)
        entries[name]=(a,data[a-v:a-v+n],offset+a-v)
    if expected is None:expected={'vsim_init':'Init','vsim_step':'Gate'}
    if set(entries)!=set(expected):raise ValueError(list(entries))
    ranges=sorted((a,a+len(b)) for a,b,_ in entries.values())
    if any(e>c for (_,e),(c,_) in zip(ranges,ranges[1:])):raise ValueError('overlap')
    return {k:(v,*entries[k]) for k,v in expected.items()}

def goals(path,name,app=False):
    rows=regions(path)
    src=['import vsim.proof.Correct','import vgc.proof.Elf']
    if app:src+=['import vgc.proof.App']
    src+=['open P4 GlideRV VSIM','namespace VSIM.'+name,'set_option maxRecDepth 120000',
          'set_option maxHeartbeats 80000000','set_option Elab.async false']
    stats={}
    header=['#pragma once','#include <stdint.h>']
    for sym,(ns,pc,b,off) in rows.items():
        n=len(b)
        stats[sym]=dict(address=hex(pc),bytes=n,instructions=n//4,sha256=sha(b),theorem=f'VSIM.{name}.{sym}_file')
        header.append('static const uint32_t '+sym+'_code[] = {'+','.join(hex(u) for (u,) in struct.iter_unpack('<I',b))+'};')
        src+=[f'def {sym}_bytes : List UInt8 := vgcElf% {pc} {n}',
              f'theorem {sym}_file : Checked {pc} {sym}_bytes {ns}.rows {ns}.size {ns}Rule := by',
              '  apply check','  · decide +kernel',f'  · exact {ns.lower()}_correct']
        roots=[sym+'_file']
        if app:
            src+=[f'theorem {sym}_flash : (vgcApp% {pc} {n}) = {sym}_bytes := by decide +kernel']
            roots+=[sym+'_flash']
        for root in roots:
            src += [f'#print axioms {root}', 'open Lean in','run_cmd do',f'  for ax in ← collectAxioms ``{root} do',
                    '    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do',
                    '      throwError "unexpected axiom {ax}"']
    (ROOT/(name+'.lean')).write_text('\n'.join(src)+'\n')
    (OUT/(name+'.h')).write_text('\n'.join(header)+'\n')
    (OUT/(name+'.json')).write_text(json.dumps(dict(elf=sha(Path(path).read_bytes()),regions=stats),indent=2)+'\n')

if __name__=='__main__':goals(sys.argv[1],sys.argv[2],len(sys.argv)>3)
