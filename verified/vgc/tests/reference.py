"""Independent mathematical reference corpus (not an RV32 implementation)."""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor, isqrt
from random import Random
from struct import pack, unpack

U32 = 2**32
ZERO = 2_000_000_000
HEIGHT = 6_553_600
rng = Random(910172)

def emit(name, args, low, high=0):
    print(name, low % U32, high % U32, *(x % U32 for x in args))

def combinations(values, count=80):
    vals = list(product(*values))
    return vals if len(vals) <= count else rng.sample(vals, count)

def point(a, v, d, g, r, field, known):
    need = min(d,2000)*r
    due = need if field else min(need,600000)
    h = 20*a-2*d*v
    used = 20*g
    stat = 3 if not known else 0 if h<130272000 or h<used+due else 1 if h<used+need else 2
    return ZERO+h-used-due,stat

def scans(ground):
    for name in ("rayScan","fieldScan"):
        for a,v,r,stride,arrival in [(HEIGHT+400000,600,1000,1000,ZERO),
                                     (HEIGHT,0,0,50,ZERO+1),(0,9375,5000,2000,ZERO-1),
                                     (20_000_000,50000,5000,1,ZERO+20)]:
            # ScanRule is defined for bounded final distance and loss product.
            if len(ground)*stride>80000 or len(ground)*stride*v>750_000_000:
                continue
            reach, active, score, where = 0, True, arrival, 0
            for i,g in enumerate(ground,1):
                d = i*stride
                margin,status = point(a,v,d,min(g,20_000_000),r,0,g<=20_000_000)
                if active and status==2: reach=d
                if status in (0,3): active=False
                if g>20_000_000: margin=0
                if margin<score: score,where=margin,d
            args=[a,v,r,stride,arrival if name=="fieldScan" else 0,0,len(ground),*ground]
            emit(name,args, *( (reach,int(active)) if name=="rayScan" else (score,where)))

def main():
    for n,e,c,s in combinations([[-5000,-1,0,1,5000]]*2+[[-10000,0,10000]]*2):
        emit("project",[n,e,c,s],n*c+e*s,e*c-n*s)
    for a,c in product([-100000000,-10001,-10000,-1,0,1,9999,10000,100000000],repeat=2):
        emit("resolve",[a,c],ceil(F(max(-a,0),10000))*65536+max(a,0)//10000,ceil(F(abs(c),10000)))
    for v,c in product([0,1,2,50,880,2048,3000],[0,1,50,879,880,2999,3000,10000]):
        forward=isqrt(max(0,v*v-c*c))
        emit("forward",[v,c],forward)
        for f in {forward,max(0,forward-1),forward+1}:
            for h,t,r in [(0,0,400),(50,0,6000),(10000,10000,970),(max(0,f-1),0,970)]:
                g=f+t-h
                good=c<v and f*f+c*c<=v*v<(f+1)**2+c*c and g>0 and 50*g>v
                emit("wind",[v,c,f,h,t,r],ceil(F(607612*v,r*g)) if good else 0,g if good else 0)
    for v in [0,1,88,150,300]:
        for w,t,r in product([0,v//2,v],[0,1,179,180],[400,970,6000]):
            turn=ceil(F(3569*t*v*v,10000*r)); speed=ceil(F(44271*(v*v-w*w),1000000))
            emit("costs",[v,w,t,r],turn,speed)
            for a in [0,100*(turn+speed),20_000_000]:
                if a<=20_000_000: emit("start",[a,turn,speed],a-100*(turn+speed))
    for a,r in product([0,20_000_000,20_000_001,U32-1],[0,1,50000,50001,U32-1]):
        emit("permit",[a,r],int(a<=20_000_000 and 0<r<=50000))
    for a,v,d,g,r,f,k in combinations([[0,HEIGHT,HEIGHT+400000,20_000_000],
        [0,600,9375,50000],[0,50,2000,5000,80000],[0,HEIGHT,HEIGHT+100000,20_000_000],
        [0,1000,5000],[0,1],[0,1]],400):
        if d*v<=750_000_000: emit("point",[a,v,d,g,r,f,k],*point(a,v,d,g,r,f,k))
    for a in [6513599,6513600,6513601,HEIGHT+50000,HEIGHT+400000,20_000_000]:
        for v in [1,600,50000]:
            emit("horizonEnd",[a,v],min(80000,max(0,(a-6513600)*10)//v+1))
    for e,s,v in product([1,50,51,80000,U32-1],[1,50,80000],[1,600,50000]):
        emit("plan",[e,s,v],min((e-1)//s,750_000_000//(s*v)))
    for seq in [[],[HEIGHT],[20_000_001],[HEIGHT]*5,[HEIGHT,20_000_001,HEIGHT],
                [HEIGHT,HEIGHT+200000,HEIGHT],[HEIGHT+400000]*4]:
        scans(seq)
    for n in range(1,50):
        scans([rng.choice([0,HEIGHT,HEIGHT+10000,20_000_000,20_000_001]) for _ in range(n)])
    for l,c,r in product([0,1,79999,80000],repeat=3):
        emit("smooth",[l,c,r],min(c,(l+2*c+r)//4))
    for exp,sign,mantissa,scale in product([0,1,100,111,112,126,127,128,142,143,144],
                  [0,1],[0,1,0x400000,0x7fffff],[1,100,10000]):
        bits=sign<<31|exp<<23|mantissa
        x=F(unpack("<f",pack("<I",bits))[0])*scale
        for bias in [0,HEIGHT]:
            emit("quant",[bits,scale,bias],bias+floor(x),bias+ceil(x))
        if exp<=143:
            y=floor(abs(x)+F(1,2))*(-1 if x<0 else 1)
            emit("nearest",[bits,scale],y)
    for w in [1,2,256,257,1296000]:
        for i,j,dr,dc in combinations([[0,w//2],[0,max(0,w-1),w],[-65536,-1,0,1,65535],[-65536,-1,0,1,65535]],100):
            row,col=i+dr,(j+dc)%w
            emit("cell",[i,j,dr+65536,dc+65536,w],row if 0<=row<w//2 else U32-1,col)
            if 0<=row<w//2:
                for corner in range(4):
                    vrow,vcol=row+corner//2,(col+corner%2)%w
                    emit("vertex",[row,col,w,corner],vrow//256*65536+vcol//256,vrow%256*256+vcol%256)
    for args in combinations([[0,12955,12956,32768,32769,32770,65535,65536]]*4,150):
        top=max(args)//2*2
        emit("peak",args,53600+ceil(F((top-12956)*125000,381)) if 12956<=top<65536 else 20_000_001,top)
    for code,l in product([1800000000,ZERO-1,ZERO,ZERO+124,ZERO+125,2400000000],[0,1600000,4800000]):
        emit("levels",[code,l],(code-1800000000)//125,1800000000+125*l)
    for raw,s,l,f,a in combinations([[0,1599999,1600000,1607999,1608000,1624000,4800000],[0,1,2],[0,1,3],[0,1],[0,1]],160):
        adjust=raw+4000*f
        tier=0 if raw<1600000 else 1+min(3,(adjust-1600000)//8000)*12+s*4+l
        emit("priority",[raw,s,l,f,a],(1+tier*5000000+adjust) if a else 0)
    for keys in [[],[0,0],[0,7,1,7],[U32-1,0,U32-1]]+[[rng.randrange(10) for _ in range(n)] for n in range(1,100)]:
        top=max(keys,default=0)
        emit("bestScan",[0]*6+[len(keys)]+keys,keys.index(top)+1 if top else 0,top)
    for b,i,h,g,r,since,dt in combinations([[0,1,2],[0,1,2],[0,1599999,1600000],[0,1599999,1600000],[0,1,2],[0,U32-100],[0,2999,3000,3001]],500):
        now=(since+dt)%U32
        contest=b!=0 and i!=0 and b!=i and not(g<1600000<=h)
        hold=contest and not(b==r and dt>=3000)
        emit("settleChoice",[b,i,h,g,r,since,now],i if hold else b,(1 if b==r else 2) if hold else 0)
    for ident,other,current,tight in product([0,65535],[ZERO-1,ZERO,ZERO+1000000,2201000000],[ZERO-1000000,ZERO,2200000000,2200000001,2400000000],[0,1]):
        emit("eligible",[ident,other,current,tight],ident if tight and current<=2200000000 and other>=ZERO and other>=current+1000000 else 65535)
    for level,reached in product([0,1599999,1600000,1601599,1601600,1603199,1603200,4800000],[0,1]):
        emit("thresholds",[level,reached],int(level>=(1600000 if reached else 1601600)),int(level>=1603200))
    for previous,dt,last,current in product([0,U32-100],[0,199,200,5000,5001],[0,1,4800000],[0,4800000]):
        now=(previous+dt)%U32
        emit("pace",[now,previous,last,current],max(200,min(dt,5000)) if last else 3000,last or current)
    for a,last,t,m,d in combinations([[0,1,1599999,1600000,4800000],[0,1599999,1600000,4800000],
                                      [0,65535,65536,131072],[0,1,1599999,1600000,4800000],[0,1,200,2999,3000,5000]],600):
        dt=min(d,3000)
        z=F(a*(3000-dt)+m*dt,3000)
        u=floor(F(t*(15000-d)+d*65536,15000)+F(1,2))
        trend=max(0,min(131072,floor(F(u*15+4*(m-last),15)+F(1,2))))
        emit("filterStep",[a,last,t,m,d],ceil(z) if m>a else floor(z),trend)
    for st,set_,clear,up,down,since,dt in product(range(4),range(2),range(2),[0,3000],[0,10000],[0,U32-100],[0,2999,3000,9999,10000]):
        active=st>=2
        wanted=clear if active else set_
        now=(since+dt)%U32
        if not wanted: result=2 if active else 0; epoch=since
        elif st%2==0: result=3 if active else 1; epoch=now
        elif dt<(down if active else up): result=st; epoch=since
        else: result=0 if active else 6; epoch=since
        emit("hold",[st,set_,clear,up,down,since,now],result,epoch)
    for m,t,s,active in product([1599999,1600000,1604800,4800000],[0,65471,65472,65536,131072],[0,1,240],[0,1]):
        future=4*m+t*s; baseline=6400000+65536*s
        emit("projection",[m,t,s,active],int(m>=1600000 and t<65472 and not active and future<baseline),int(future>=baseline+19200))
    for m,short,shrink in product([1599999,1604800,4800000],range(7),range(7)):
        emit("alert",[m,short,shrink],int(m<1604800 or short>=2 or shrink>=2),2 if short>3 else 1 if shrink>3 else 0)

if __name__ == "__main__":
    main()
