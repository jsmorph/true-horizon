"""Independent unbounded-time trace oracle vs objdump execution of the release link."""
import sys, random, struct, itertools
sys.path.insert(0,'vgc/bench')
from execute import Machine, Image

ELF=Image('build/vsim/vsim.elf')
M=2**32-1
U=2**64
BASE=0x20000000
rng=random.Random(8129)
calls=0

def pair(n):return [n&M,(n>>32)&M]
def invoke(name,state,event):
    global calls
    calls+=1
    words=state+event+[rng.getrandbits(32) for _ in range(317)]
    assert len(words)==358
    buf=struct.pack('<358I',*words)
    cpu=Machine(ELF,[(BASE-4,b'left',False,'left'),(BASE,buf,True,'data'),
                     (BASE+1432,b'end!',False,'right')])
    stats=cpu.run('vsim_'+name,[BASE],1342)
    assert stats['instructions']==(82 if name=='init' else 1342)
    assert stats['stack_bytes']==0 and set(stats['access'])=={'data_read','data_write'}
    got=[cpu.mem(BASE+4*i,4,account=False) for i in range(41)]
    assert stats['return_words'][0]==got[0] and got[18:]==event
    return got[:18]

class Trace:
    def __init__(self,sid=9):
        self.sid=sid
        self.words=invoke('init',[rng.getrandbits(32) for _ in range(18)],[sid]+22*[0])
        assert self.words==[0,0,sid]+[0]*15
        self.log=[]
        self.run=[]
        self.issued=[]
        self.start=0
        self.previous=(0,0,0)
        self.dead=False
    def event(self,t,kind=1,seq=None,lo=None,hi=None,arrival=None,until=None,live=1,
              clock=1,number=None,ticket=None,binding=None):
        high=max([s for k,s,_,_ in self.log if k==1],default=0)
        prev,last=(self.log[-1][2:]) if self.log else (0,0)
        if number is None:number=(last+1)&M
        if binding is None:binding=self.sid
        if seq is None:seq=(high+1)&M
        if lo is None:lo=t
        if hi is None:hi=lo
        if arrival is None:arrival=hi
        if until is None:until=U-1
        if ticket is None:ticket=(0,0,0,0,0)
        sid,g,s,issued,end=ticket
        e=[binding,kind,number,*pair(t),clock,live,seq,*pair(lo),*pair(hi),*pair(arrival),
           *pair(until),sid,g,s,*pair(issued),*pair(end)]
        got=invoke('step',self.words,e)
        self.dead |= (not self.sid or self.sid!=binding or number!=last+1 or
                      t<prev or clock!=1 or kind not in (1,2,3))
        low,upper,expires=self.previous
        stream=bool(self.run and t<expires and t-low<=500000 and low+500000<U)
        clean=stream and live==1 and not self.dead
        prior=self.run if clean else []
        gen=next((n for _,_,n,ok in prior if ok),0)
        receipt=(sid==self.sid and g==self.words[13] and 0<s<=high and issued<=t<end)
        order=seq>high and (not high or lo>upper)
        deadline=min(lo+1500000,until)
        dates=lo<=hi<=arrival<=t<deadline and hi-lo<=50000 and lo+1500000<U
        self.run=prior
        permit=False
        if kind==1:
            if not (live==1 and not self.dead and order and dates):
                self.run=[]
            else:
                if seq!=high+1:self.run=[]
                if not self.run:self.start=hi
                permit=bool(self.run and lo-self.run[0][1]>=200000)
                self.run.append((lo,hi,number,permit))
                self.previous=lo,hi,deadline
                if permit:self.issued.append((self.sid,gen or number,seq,t,deadline))
            high=max(high,seq)
        elif kind==3:
            permit=bool(gen and receipt)
        self.log.append((kind,seq,t,number))
        current=next((n for _,_,n,ok in self.run if ok),0)
        mode=2 if current else 1 if self.run else 3
        reason=sum(1<<i for i,b in enumerate([self.dead,live!=1,kind==1 and not order,
                   kind==1 and not dates,kind!=1 and not stream,mode==1,kind==3 and not receipt]) if b)
        expected=[int(permit),reason,self.sid,number,*pair(t),high,
                  *(w for n in self.previous for w in pair(n)),current,mode,int(self.dead),*pair(self.start)]
        assert got==expected,(self.words,e,got,expected)
        self.words=got
        return permit

def cases():
    # All small-domain event histories, including healthy and interrupted recovery.
    for history in itertools.product(range(5),repeat=3):
        a=Trace()
        for i,k in enumerate(history):
            a.event(200000*i,kind=[1,1,2,3,1][k],live=0 if k==1 else 1,
                    seq=1 if k==4 else None,ticket=a.issued[-1] if a.issued else None)
    for start in [0,2**32-110000,U-1500001,U-1500000]:
        for width in [0,50000,50001]:
            for dt in [199999,200000,200001,500000,500001]:
                a=Trace()
                a.event(start+width,lo=start,hi=start+width)
                a.event(start+width+dt)
    for bad in [dict(clock=2),dict(clock=0),dict(binding=12),dict(live=0),dict(live=2),
                dict(live=3),dict(seq=0),dict(seq=2),dict(seq=1),dict(seq=4),dict(number=7),
                dict(lo=199999),dict(hi=200000),dict(lo=400000),dict(arrival=300001),
                dict(until=300000),dict(kind=0),dict(kind=M),dict(number=0)]:
        a=Trace()
        a.event(0)
        assert a.event(200000)
        old=a.issued[-1]
        assert not a.event(300000,**bad)
        a.event(310000)
        a.event(510000)
        assert not a.event(510000,kind=3,ticket=old)
    a=Trace()
    a.event(0)
    assert a.event(200000,until=500000)
    old=a.issued[-1]
    assert a.event(400000)
    for i in range(5):
        changed=list(old)
        changed[i]=[5,77,M,499999,1][i]
        assert not a.event(410000,kind=3,ticket=changed)
    assert a.event(499999,kind=3,ticket=old)
    assert not a.event(500000,kind=3,ticket=old)
    assert not a.event(499999,kind=3,ticket=old)
    assert not a.event(600000)
    b=Trace(10)
    b.event(0)
    b.event(200000)
    assert not b.event(250000,kind=3,ticket=old)
    assert not Trace(0).event(1)
    # Valid high-water states close to exhaustion, without four billion setup calls.
    for n in [M-1,M]:
        a=Trace()
        a.words[3]=n
        a.log.append((2,0,0,n))
        a.event(100000)
        assert not a.event(310000)
    for _ in range(24):
        a=Trace()
        t=2**32-600000
        for _ in range(42):
            t+=rng.choice([0,50000,100000,200000,249999,500000,500001])
            ticket=rng.choice(a.issued) if a.issued else None
            a.event(t,kind=rng.choice([1,1,1,1,2,3,3]),live=rng.choice([1]*12+[0,2]),
                    lo=t-rng.choice([0,1000,10000]),ticket=ticket)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    cases()
    print(calls,'RV32 calls matched all 18 output words, return values and guards')
