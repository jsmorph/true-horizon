"""Bounded ELF/disassembly execution harness for benchmark instrumentation.
This is test infrastructure, not the LeanExe semantics or a timing simulator.
Unsupported operations, memory accesses, alignment or control flow fail closed.
"""
import collections
import ctypes
import math
import re
import struct
import subprocess
from pathlib import Path

MASK=0xffffffff
STACK_TOP=0x70020000
RET=0x7ffffffc
def u(x): return x & MASK
def s(x): return x if x<2**31 else x-2**32
def f32(x):
    try: return struct.unpack('<I',struct.pack('<f',x))[0]
    except OverflowError: return 0xff800000 if x<0 else 0x7f800000
def fl(x): return struct.unpack('<f',struct.pack('<I',u(x)))[0]
def reg(x): return int(x[1:])
def imm(x): return int(x,0)
lib=ctypes.CDLL(None)
lib.fmaf.argtypes=[ctypes.c_float]*3
lib.fmaf.restype=ctypes.c_float

class Image:
    def __init__(self,path,tool='riscv32-esp-elf-'):
        self.path=Path(path)
        self.bytes=self.path.read_bytes()
        b=self.bytes
        assert b[:7]==b'\x7fELF\x01\x01\x01' and struct.unpack_from('<HH',b,16)==(2,243)
        off=struct.unpack_from('<I',b,28)[0]
        stride,n=struct.unpack_from('<HH',b,42)
        self.segments=[]
        for i in range(n):
            typ,off2,addr,_,size,mem,flags,_=struct.unpack_from('<8I',b,off+i*stride)
            if typ==1:
                self.segments.append((addr,b[off2:off2+size]+bytes(mem-size),flags))
        self.symbols={}
        for line in subprocess.check_output([tool+'nm','-S','--defined-only',str(path)],text=True).splitlines():
            parts=line.split()
            if len(parts)==4:
                a,n,_,name=parts
                self.symbols[name]=(int(a,16),int(n,16))
        self.instructions={}
        cmd=[tool+'objdump','-D','-j','.text','-M','numeric,no-aliases',str(path)]
        for line in subprocess.check_output(cmd,text=True).splitlines():
            m=re.match(r'^\s*([0-9a-f]+):\s+([0-9a-f]{4,8})\s+([.\w]+)\s*(.*)',line)
            if not m: continue
            a,raw,op,rest=m.groups()
            a,raw,n=int(a,16),int(raw,16),len(raw)//2
            assert any(v<=a and a+n<=v+len(data) and flags&1 and int.from_bytes(data[a-v:a-v+n],'little')==raw for v,data,flags in self.segments),(path,line)
            args=rest.split('#')[0].strip().split(',')
            args=[arg.strip().split(' ')[0] for arg in args if arg.strip()]
            self.instructions[a]=(n,op,args)
        # Function coverage and call-work attribution, from ELF symbol ranges.
        self.owner={}
        for name,(address,size) in self.symbols.items():
            if address in self.instructions:
                for a in range(address,address+size,2):
                    if a in self.instructions:self.owner[a]=name

class Machine:
    def __init__(self,img,regions):
        self.img=img
        self.memory=[(a,bytearray(d),bool(flags&2),'elf') for a,d,flags in img.segments]
        self.memory += [(a,bytearray(d),w,name) for a,d,w,name in regions]
        self.memory.append((STACK_TOP-131072,bytearray(131072),True,'stack'))
        for i,(a,b,_,_) in enumerate(self.memory):
            assert not any(a<c+len(d) and c<a+len(b) for c,d,_,_ in self.memory[:i]),'overlapping memory regions'
        self.count=collections.Counter();self.access=collections.Counter();self.functions=collections.Counter()
        self.x=[0]*32;self.f=[0]*32;self.fflags=0
        self.x[2]=STACK_TOP;self.x[1]=RET;self.low=STACK_TOP
    def mem(self,a,n,write=None,account=True):
        assert a%n==0,(hex(a),n)
        for base,buf,w,name in self.memory:
            if base<=a and a+n<=base+len(buf):
                if account: self.access[name+('_write' if write is not None else '_read')]+=n
                if write is None: return int.from_bytes(buf[a-base:a-base+n],'little')
                assert w,('write read-only',name,hex(a))
                buf[a-base:a-base+n]=(write&((1<<(8*n))-1)).to_bytes(n,'little')
                return
        raise ValueError(('unmapped access',hex(a),n))
    def run(self,name,args,budget=20_000_000):
        x,f=self.x,self.f
        for i,a in enumerate(args): x[10+i]=u(a)
        # Sentinel preservation checks for ABI nonvolatile integer/FP registers.
        nonvolatile=[8,9,*range(18,28)]
        for i in nonvolatile: x[i]=0x71660000+i;f[i]=0x3f800000+i
        before=[(x[i],f[i]) for i in nonvolatile]
        pc=self.img.symbols[name][0];self.steps=0
        def get(a): return x[reg(a)]
        def fx(a): return fl(f[reg(a)])
        def put(a,v): x[reg(a)]=u(v) if a!='x0' else 0
        def fp(a,v): f[reg(a)]=f32(v)
        def address(arg):
            m=re.fullmatch(r'(-?(?:0x[0-9a-f]+|[0-9]+))\((x[0-9]+)\)',arg)
            assert m,arg
            return u(imm(m[1])+get(m[2]))
        def branch(a): return int(a,16)
        while pc!=RET:
            self.steps+=1
            if self.steps>budget: raise RuntimeError(('instruction budget',name,hex(pc)))
            try: length,op,a=self.img.instructions[pc]
            except KeyError: raise ValueError(('invalid PC',name,hex(pc))) from None
            nxt=pc+length;self.count[op]+=1;self.functions[self.img.owner.get(pc,"<unnamed>")]+=1
            try:
                if op in ('lui','c.lui'): put(a[0],imm(a[1])<<12)
                elif op=='auipc': put(a[0],pc+(imm(a[1])<<12))
                elif op in ('addi','andi','ori','xori','slti','sltiu','slli','srli','srai','c.addi4spn'):
                    d,b,c=a;v=get(b);k=imm(c)
                    if op in ('addi','c.addi4spn'): r=v+k
                    elif op=='andi': r=v&k
                    elif op=='ori': r=v|k
                    elif op=='xori': r=v^k
                    elif op=='slti': r=s(v)<k
                    elif op=='sltiu': r=v<u(k)
                    elif op=='slli': r=v<<(k&31)
                    elif op=='srli': r=v>>(k&31)
                    else:r=s(v)>>(k&31)
                    put(d,r)
                elif op in ('c.addi','c.addi16sp','c.andi','c.slli','c.srli','c.srai','c.li'):
                    d,k=a;v=get(d);k=imm(k)
                    if op=='c.li':r=k
                    elif op in ('c.addi','c.addi16sp'):r=v+k
                    elif op=='c.andi':r=v&k
                    elif op=='c.slli':r=v<<(k&31)
                    elif op=='c.srli':r=v>>(k&31)
                    else:r=s(v)>>(k&31)
                    put(d,r)
                elif op in ('add','sub','or','and','xor','sll','srl','sra','slt','sltu','mul','mulh','mulhu','mulhsu','div','divu','rem','remu','c.add','c.sub','c.or','c.and','c.xor','c.mv'):
                    d=a[0];b,c=a[1:] if len(a)==3 else a
                    p,q=get(b),get(c);k=op.removeprefix('c.')
                    if k=='mv':r=q
                    elif k=='add':r=p+q
                    elif k=='sub':r=p-q
                    elif k=='or':r=p|q
                    elif k=='and':r=p&q
                    elif k=='xor':r=p^q
                    elif k=='sll':r=p<<(q&31)
                    elif k=='srl':r=p>>(q&31)
                    elif k=='sra':r=s(p)>>(q&31)
                    elif k=='slt':r=s(p)<s(q)
                    elif k=='sltu':r=p<q
                    elif k=='mul':r=p*q
                    elif k=='mulhu':r=(p*q)>>32
                    elif k=='mulh':r=(s(p)*s(q))>>32
                    elif k=='mulhsu':r=(s(p)*q)>>32
                    elif k in ('divu','remu'):r=(p//q if q else MASK) if k=='divu' else (p%q if q else p)
                    else:
                        P,Q=s(p),s(q);quot=(abs(P)//abs(Q))*(-1 if (P<0)!=(Q<0) else 1) if Q else -1
                        r=quot if k=='div' else P-quot*Q
                    put(d,r)
                elif op in ('lw','lh','lhu','lb','lbu','flw','c.lw','c.lwsp','c.flw','c.flwsp'):
                    d,b=a;k=op.removeprefix('c.').removesuffix('sp')
                    n={'lb':1,'lbu':1,'lh':2,'lhu':2,'lw':4,'flw':4}[k]
                    v=self.mem(address(b),n)
                    if k in ('lb','lh') and v>>(n*8-1):v-=1<<(n*8)
                    if k=='flw':f[reg(d)]=v
                    else:put(d,v)
                elif op in ('sw','sh','sb','fsw','c.sw','c.swsp','c.fsw','c.fswsp'):
                    d,b=a;k=op.removeprefix('c.').removesuffix('sp')
                    self.mem(address(b),{'sb':1,'sh':2,'sw':4,'fsw':4}[k],f[reg(d)] if k=='fsw' else get(d))
                elif op in ('beq','bne','blt','bge','bltu','bgeu','c.beqz','c.bnez'):
                    if len(a)==2:p,q,t=get(a[0]),0,a[1]
                    else:p,q,t=get(a[0]),get(a[1]),a[2]
                    take={'beq':p==q,'bne':p!=q,'blt':s(p)<s(q),'bge':s(p)>=s(q),'bltu':p<q,'bgeu':p>=q,'c.beqz':p==q,'c.bnez':p!=q}[op]
                    if take:nxt=branch(t)
                    self.count['branch_taken' if take else 'branch_not_taken']+=1
                elif op in ('jal','c.j','c.jal','jalr','c.jr','c.jalr'):
                    if op in ('jal','c.j','c.jal'):
                        d,t=a if op=='jal' else ('x1' if op=='c.jal' else 'x0',a[0]);target=branch(t)
                    elif op=='jalr':d,t=a;target=address(t)&~1
                    else:d,target=('x1' if op=='c.jalr' else 'x0'),get(a[0])&~1
                    put(d,nxt);nxt=target
                elif op=='fmv.w.x':f[reg(a[0])]=get(a[1])
                elif op=='fmv.x.w':put(a[0],f[reg(a[1])])
                elif op.startswith('fsgnj'):
                    d,b,c=a;p,q=f[reg(b)],f[reg(c)]
                    sign=(p^q) if op=='fsgnjx.s' else (~q if op=='fsgnjn.s' else q)
                    f[reg(d)]=(p&0x7fffffff)|(sign&0x80000000)
                elif op in ('feq.s','flt.s','fle.s'):
                    d,b,c=a;p,q=fx(b),fx(c)
                    if math.isnan(p) or math.isnan(q):
                        if op!='feq.s':self.fflags|=16
                        r=0
                    else:r={'feq.s':p==q,'flt.s':p<q,'fle.s':p<=q}[op]
                    put(d,r)
                elif op=='fclass.s':
                    d,b=a;v=f[reg(b)];sign=v>>31;exp=v>>23&255;frac=v&0x7fffff
                    j=(0 if sign else 7) if exp==255 and frac==0 else (9 if frac&0x400000 else 8) if exp==255 else (3 if sign else 4) if exp==frac==0 else (2 if sign else 5) if exp==0 else (1 if sign else 6)
                    put(d,1<<j)
                elif op in ('fcvt.s.w','fcvt.s.wu'):
                    fp(a[0],s(get(a[1])) if op=='fcvt.s.w' else get(a[1]))
                elif op in ('fcvt.w.s','fcvt.wu.s'):
                    d,b,*rm=a;p=fx(b);unsigned=op=='fcvt.wu.s';lo,hi=(0,MASK) if unsigned else (-2**31,2**31-1)
                    assert not rm or rm==['rtz'],rm
                    r=hi if math.isnan(p) or p>=hi else lo if p<=lo else math.trunc(p) if rm else round(p)
                    put(d,r)
                elif op in ('fadd.s','fsub.s','fmul.s','fdiv.s','fmin.s','fmax.s','fsqrt.s'):
                    d,b,*c=a;p=fx(b);q=fx(c[0]) if c else None
                    if op=='fadd.s':r=p+q
                    elif op=='fsub.s':r=p-q
                    elif op=='fmul.s':r=p*q
                    elif op=='fdiv.s':
                        r=p/q if q!=0 else math.nan if p==0 or math.isnan(p) else math.copysign(math.inf,math.copysign(1,p)*math.copysign(1,q))
                    elif op=='fsqrt.s':r=math.sqrt(p) if p>=0 else math.nan
                    elif math.isnan(p):r=q
                    elif math.isnan(q):r=p
                    elif p==q==0:r=-0.0 if (op=='fmin.s' and (math.copysign(1,p)<0 or math.copysign(1,q)<0)) or (op=='fmax.s' and math.copysign(1,p)<0 and math.copysign(1,q)<0) else 0.0
                    else:r=min(p,q) if op=='fmin.s' else max(p,q)
                    fp(d,r)
                elif op in ('fmadd.s','fmsub.s','fnmsub.s','fnmadd.s'):
                    d,b,c,e=a;p,q,r=fx(b),fx(c),fx(e)
                    fp(d,lib.fmaf(-p if op.startswith('fn') else p,q,-r if op in ('fmsub.s','fnmadd.s') else r))
                elif op in ('csrrs','csrrw','csrrsi'):
                    d,csr,b=a
                    if csr=='frm':
                        assert op=='csrrs' and b=='x0','non-RNE rounding not supported'
                        put(d,0)
                    else:
                        assert csr=='fflags',csr
                        old=self.fflags
                        if op=='csrrw':self.fflags=get(b)&31
                        else:self.fflags|=(imm(b) if op=='csrrsi' else get(b))&31
                        put(d,old)
                elif op in ('c.nop','fence'):pass
                else:raise ValueError(('unsupported opcode',op))
            except Exception as e:
                raise RuntimeError((name,hex(pc),op,a,str(e))) from e
            assert x[0]==0
            self.low=min(self.low,x[2])
            assert STACK_TOP-131072<=x[2]<=STACK_TOP
            pc=u(nxt)
        assert x[2]==STACK_TOP,'unbalanced stack'
        assert before==[(x[i],f[i]) for i in nonvolatile],'ABI register preservation'
        return dict(instructions=self.steps,stack_bytes=STACK_TOP-self.low,access=dict(self.access),
                    opcounts=dict(self.count),function_instructions=dict(self.functions),return_words=x[10:12])
