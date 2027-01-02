"""Reproduce target-code footprint and bounded instruction/memory observations."""
import hashlib
import json
import math
import os
import statistics
import struct
import subprocess
from pathlib import Path
from execute import Image,Machine,f32,fl,u,s

OUT=Path("build/vgc/bench")
TOOL=os.environ.get("RV32_PREFIX","riscv32-esp-elf-")
archive=Path("vgc/dist/libvgc.a")
release=json.loads(Path("vgc/evidence.json").read_text())
assert hashlib.sha256(archive.read_bytes()).hexdigest()==release["archive_sha256"]
recorded=release["regions"]
ops=("flight","arrival","field","ray","choose")
images={}
def digest(b):return hashlib.sha256(b).hexdigest()
def read(img,a,n):
    for base,data,_ in img.segments:
        if base<=a and a+n<=base+len(data):return data[a-base:a-base+n]
    raise ValueError((a,n))
def footprint(img):
    sections={}
    for line in subprocess.check_output([TOOL+"size","-A",str(img.path)],text=True).splitlines():
        cols=line.split()
        if len(cols)==3 and cols[0].startswith(".") and cols[1].isdigit():sections[cols[0]]=int(cols[1])
    leaves={}
    for name,(address,size) in img.symbols.items():
        if name.startswith("glide_"):
            assert name in recorded
            data=read(img,address,size)
            assert size==recorded[name]["bytes"] and digest(data)==recorded[name]["sha256"],name
            leaves[name]=size
    # The stock chooser refers to the shared builtin airport table. It is
    # already resident in both full Horizon builds, not calculation code.
    db=sum(size for name,(_,size) in img.symbols.items() if "builtin" in name and "airportsE" in name)
    layout=img.symbols.get("bench_layout",(0,0))[1]
    return {"elf_sha256":digest(img.bytes),"text":sections.get(".text",0),"rodata":sections.get(".rodata",0),
            "shared_airport_table":db,"test_layout":layout,
            "text_plus_private_rodata":sections.get(".text",0)+sections.get(".rodata",0)-db-layout,
            "data":sections.get(".data",0),"bss":sections.get(".bss",0),
            "vgc_leaf_bytes":sum(leaves.values()),"vgc_leaf_symbols":leaves}
sizes={}
for back in ("stock","vgc"):
    for op in (*ops,"all"):
        img=Image(OUT/f"{back}-{op}.elf",TOOL)
        images[back,op]=img
        sizes[f"{back}-{op}"]=footprint(img)

P,H,C,B=0x300000,0x400000,0x500000,0x600000
N=4000
BASE=dict(altitude=9500,track=0,ias=88,windN=-10,windE=15,speed=88,ratio=9.7,reserve=1000,
          bearing=25,north=5*1852,east=0,field=300,step=.05)
cases=[
 ("moderate_wind",{},200,None),
 ("still_air",dict(track=0,windN=0,windE=0,bearing=0),200,None),
 ("turn_and_slow",dict(track=180,ias=65,bearing=35,windN=-20,windE=10),200,None),
 ("strong_headwind",dict(track=0,bearing=0,windN=-70,windE=15),200,None),
 ("crosswind_reject",dict(track=0,bearing=0,windN=0,windE=150),200,None),
 ("long_field",dict(altitude=15000,north=15*1852,windN=0,windE=0,bearing=0),200,None),
 ("short_field",dict(north=.75*1852,windN=0,windE=0,bearing=0),200,None),
 ("early_ridge",dict(bearing=0,windN=0,windE=0),200,(0,12000)),
 ("late_ridge",dict(bearing=0,windN=0,windE=0),200,(79,12000)),
 ("missing_sample",dict(bearing=0,windN=0,windE=0),200,(39,math.nan)),
 ("exact_reach_boundary",dict(altitude=4000,track=math.nan,ias=math.nan,windN=0,windE=0,
     bearing=0,ratio=fl(f32(fl(f32(6076.12))/600)),field=0,north=5*1852),0,None),
]
def run_path(back,op,values,ground,ridge):
    heights=[ground]*N
    if ridge:heights[ridge[0]]=ridge[1]
    codes=[20000001 if math.isnan(v) else 6553600+math.ceil(v*100) for v in heights]
    inputs=[values[k] for k in BASE]
    packet=struct.pack("<13f4I5f3I",*inputs,N,H,C,B,*([0]*8))
    regions=[(P,packet,True,"fixture"),(H,struct.pack(f"<{N}f",*heights),False,"heights"),
             (C,struct.pack(f"<{N}I",*codes),False,"codes"),(B,bytes(320000),True,"scratch")]
    m=Machine(images[back,op],regions)
    r=m.run("bench_"+op,[P])
    out=[m.mem(P+i*4,4,account=False) for i in range(17,25)]
    val=[fl(v) if math.isfinite(fl(v)) else None for v in out[:5]]
    r["result"]=dict(zip(("margin","at","rate","start","ground_speed","reads","judged","terrain_limited"),val+out[5:]))
    assert r["result"]["reads"]<N
    if back=="vgc" and op in ("field","ray"):
        assert r["access"].get("scratch_write",0)==4*r["result"]["reads"]
    # Metrics are determined by the executed program; record rather than
    # treating a conservative difference as incorrect.
    return r
observations=[]
for name,override,ground,ridge in cases:
    vals=BASE|override
    for op in ops[:-1]:
        result={back:run_path(back,op,vals,ground,ridge) for back in ("stock","vgc")}
        observations.append({"case":name,"operation":op,"stock":result["stock"],"vgc":result["vgc"]})
        a,b=(result[k] for k in ("stock","vgc"))
        print(f"{op:7} {name:23} {a['instructions']:7} {b['instructions']:7} "
              f"stack {a['stack_bytes']}/{b['stack_bytes']} reads {a['result']['reads']}/{b['result']['reads']} "
              f"result {a['result']['margin']:.6g}/{b['result']['margin']:.6g}")
def row(case,op):return next(r for r in observations if r["case"]==case and r["operation"]==op)
assert row("exact_reach_boundary","ray")["stock"]["result"]["margin"]<5
assert row("exact_reach_boundary","ray")["vgc"]["result"]["margin"]==5
assert row("missing_sample","field")["stock"]["result"]["judged"]==1
assert row("missing_sample","field")["vgc"]["result"]["judged"]==0
assert row("early_ridge","ray")["stock"]["result"]["reads"]==1
assert row("early_ridge","ray")["vgc"]["result"]["margin"]==0
assert row("crosswind_reject","arrival")["stock"]["result"]["judged"]==0
assert row("crosswind_reject","arrival")["vgc"]["result"]["judged"]==0

def choose(back,count,scenario,inc):
    img=images[back,"choose"]
    addr,n=img.symbols["bench_layout"];assert n==64
    L=struct.unpack("<16I",read(img,addr,n))
    rsize,countoff,fieldoff,fsize,idoff,ftoff,csize,cio,cri,csi,asize,flags,length,code,surf,lrank=L
    result=bytearray(rsize);chooser=bytearray(csize);airport=bytearray(asize*12)
    struct.pack_into("<i",result,countoff,count)
    struct.pack_into("<HH",chooser,cio,inc,65535)
    assert cri==cio+2
    for i in range(count):
        base=fieldoff+i*fsize
        margin=(300+100*i if scenario=="reachable" else -100-i*20 if scenario=="short" else (-100 if i==0 else 60 if i==1 else -1000-i))
        S=2 if scenario=="boundary" else 1+(i%2);K=3 if scenario=="boundary" else 1+i%3
        struct.pack_into("<H",result,base+idoff,i)
        struct.pack_into("<f",result,base+ftoff,margin)
        airport[asize*i+flags]=4 if S==2 else 8
        airport[asize*i+length]=10*K
        if back=="vgc":
            struct.pack_into("<I",result,base+code,2000000000+margin*2000)
            struct.pack_into("<I",result,base+surf,S)
            struct.pack_into("<I",result,base+lrank,K)
    m=Machine(img,[(P,result,False,"result"),(H,chooser,True,"chooser"),(C,airport,False,"airport")])
    output=m.run("bench_choose",[H,P,1000,C])
    output["result"]={"selected_index":s(output["return_words"][0]),"chooser_bytes":csize,"result_bytes":rsize}
    return output
for count,case,inc in [(1,"reachable",65535),(4,"reachable",65535),(12,"reachable",65535),(12,"short",65535),(12,"boundary",0)]:
    a,b=(choose(k,count,case,inc) for k in ("stock","vgc"))
    label=f"{count}_{case}"
    observations.append({"case":label,"operation":"choose","stock":a,"vgc":b})
    print(f"choose  {label:23} {a['instructions']:7} {b['instructions']:7} stack {a['stack_bytes']}/{b['stack_bytes']} result {a['result']['selected_index']}/{b['result']['selected_index']}")
    if case=="boundary":assert a["result"]["selected_index"]==0 and b["result"]["selected_index"]==1
    else:assert a["result"]["selected_index"]==b["result"]["selected_index"]

# Validate the benchmark counter against exact VGC scan step theorems,
# and outputs against an independent integer reference, with the actual ELF bytes.
raw=[]
for op in ("rayScan","fieldScan","bestScan"):
    img=images["vgc","all"]
    for n in (0,1,12,100,500):
        if op=="bestScan":
            data=[i+1 for i in range(n)]
            args=[0,0,0,0,0,0,n,H]
            expected=(n,n)
            steps=5+12*n
        else:
            stride=50;start=6953600;rate=600;reserve=1000
            data=[6553600]*n
            arrival=2000000000+4000*2000
            args=[start,rate,reserve,stride,arrival if op=="fieldScan" else 0,0,n,H]
            current=arrival;at=0;active=1;reach=0
            for i,g in enumerate(data,1):
                d=i*stride;h=20*start-2*d*rate;need=min(d,2000)*reserve
                q=min(need,600000);margin=2000000000+h-20*g-q
                if margin<current:current,at=margin,d
                if h<130272000 or h<20*g+q:active=0
                if active and h>=20*g+need:reach=d
            expected=(reach,active) if op=="rayScan" else (current,at)
            steps=(13+47*n) if op=="rayScan" else (12+34*n)
        m=Machine(img,[(H,struct.pack(f"<{n}I",*data),False,"array")])
        r=m.run("glide_"+op,args)
        assert r["instructions"]==steps and r["return_words"]==list(expected) and r["stack_bytes"]==0,(op,n,r,expected,steps)
        assert r["access"].get("array_read",0)==4*n and not r["access"].get("array_write",0)
        raw.append(dict(operation=op,count=n,instructions=steps,stack_bytes=0,bytes_read=4*n,return_words=expected))
print("Exact VGC scan counts and results:",len(raw),"checks")
# Independent execution of actual C++ source on the host, with native host
# math plus the pre-existing independent VGC interpreter. No timing from
# the host is mixed into the target benchmark.
cross_checks=[]
path_rows=[r for r in observations if r["operation"]!="choose"]
inputs={name:(BASE|over,g,r) for name,over,g,r in cases}
for back in ("stock","vgc"):
    lines=[]
    for r in path_rows:
        values,g,ridge=inputs[r["case"]]
        lines.append(" ".join(map(str,[r["operation"],*[f32(values[k]) for k in BASE],f32(g),
                      ridge[0] if ridge else N,f32(ridge[1] if ridge else math.nan)])))
    out=subprocess.run([str(OUT/f"host-{back}")],input="\n".join(lines)+"\n",text=True,capture_output=True,check=True).stdout.splitlines()
    assert len(out)==len(path_rows)
    max_error=0.
    for r,line in zip(path_rows,out):
        bits=list(map(int,line.split())); assert len(bits)==8
        for j,(key,target) in enumerate(r[back]["result"].items()):
            host=fl(bits[j]) if j<5 else bits[j]
            if target is None:assert not math.isfinite(host),(back,r["operation"],key,host)
            elif j>=5:assert target==host,(back,r["operation"],key,target,host)
            else:
                error=abs(target-host)
                assert error<=.01,(back,r["operation"],key,target,host)
                max_error=max(error,max_error)
    cross_checks.append({"backend":back,"cases":len(path_rows),"max_absolute_numeric_delta":max_error,"status":"pass"})
print("Independent host C++ / VGC interpreter checks:",cross_checks)

summary={}
for op in ops:
    rows=[r for r in observations if r["operation"]==op]
    ratios=[r["vgc"]["instructions"]/r["stock"]["instructions"] for r in rows]
    summary[op]={"cases":len(rows),"median_instruction_ratio":statistics.median(ratios),
                 "min_instruction_ratio":min(ratios),"max_instruction_ratio":max(ratios),
                 "max_stack_stock":max(r["stock"]["stack_bytes"] for r in rows),
                 "max_stack_vgc":max(r["vgc"]["stack_bytes"] for r in rows)}
print(json.dumps({"sizes":{k:{j:v for j,v in d.items() if j not in ("elf_sha256","vgc_leaf_symbols")} for k,d in sizes.items()},"summary":summary},indent=2))
payload={"scope":"Freestanding ESP32-P4 RV32 instruction observations; no WAMR; no hardware cycles/WCET; VGC leaves match released proved bytes, the measurement harness and C++ caller are not proved.",
         "compiler":(OUT/"compiler.txt").read_text().splitlines()[0],"archive_sha256":release["archive_sha256"],
         "source_sha256":{p:digest(Path(p).read_bytes()) for p in ("../firmware/panel/Glide.h","build/core/glide/firmware/panel/Glide.h","rv32/glide/Kernel.h","rv32/glide/Transfer.S","vgc/bench/Paths.cpp","vgc/bench/Host.cpp","vgc/bench/execute.py","vgc/bench/measure.py","vgc/bench/build.sh","vgc/bench/bench.ld")},
         "fixture_inputs":{name:{"ask":{k:v if math.isfinite(v) else None for k,v in (BASE|over).items()},"flat_height":g,"changed_sample":(r[0],r[1] if math.isfinite(r[1]) else None) if r else None} for name,over,g,r in cases},
         "size":sizes,"summary":summary,"observations":observations,"raw_scan_proof_count_checks":raw,"independent_host_checks":cross_checks}
(OUT/"measurements.json").write_text(json.dumps(payload,indent=2,allow_nan=False)+"\n")
