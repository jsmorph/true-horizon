"""Full-log oracle vs execution of the linked RV32 words, without a slot fold."""
from collections import Counter
from dataclasses import dataclass
from itertools import permutations, product
import json
from pathlib import Path
from random import Random
import struct
import sys

sys.path.insert(0, "vsim/tools")
from image import regions
sys.path.insert(0, "vgc/bench")
from execute import Image, Machine

OUT = Path("build/pair")
IMAGE = Image(OUT / "pair.elf")
MASK, MAX, WEEK = 2**32 - 1, 2**64 - 1, 604800000
LAG = 250000
rng = Random(87389)
counts = Counter()
OPEN, PVT, COV, THROUGH = range(1,5)

def limbs(t):
    assert 0 <= t <= MAX
    return [t & MASK, t >> 32]

def native(init, state, event):
    # Re-randomize every scratch word. Zero and high word-aligned addresses
    # exercise both limits of the no-wrap caller contract.
    addr = rng.choice([4, 0x20000000, 2**32 - 436*4 - 4])
    words = state + event + [rng.getrandbits(32) for _ in range(390)]
    image = struct.pack("<436I",*words)
    cpu = Machine(IMAGE,[(addr-4,b"ABCD",False,"low"),(addr,image,True,"context"),
                         (addr+len(image),b"EFGH",False,"high")])
    sym = "vsim_pair_init" if init else "vsim_pair_step"
    info = cpu.run(sym,[addr],1710)
    counts[sym] += 1
    assert info["instructions"] == (162 if init else 1710)
    assert info["stack_bytes"] == 0 and set(info["access"]) == {"context_read","context_write"}
    out = [cpu.mem(addr+4*i,4,account=False) for i in range(46)]
    assert out[0] == info["return_words"][0] and out[37:] == event
    assert cpu.mem(addr-4,4,account=False) == int.from_bytes(b"ABCD","little")
    assert cpu.mem(addr+len(image),4,account=False) == int.from_bytes(b"EFGH","little")
    return out[:37]

@dataclass
class Epoch:
    key: tuple
    measured: int
    end: int = None

    def snapshot(self, records, closing):
        # Always reconstruct all occurrences for this key. Previous closures
        # stop the log at their own prefix even on a later contract fault.
        known = [(k,t,v,i) for key,k,t,v,i in records[:self.end]
                 if key == self.key and t <= self.measured+LAG]
        p, c = [[i for k,t,v,i in known if k == kind and t >= self.measured]
                for kind in [PVT,COV]]
        bad = any(t < self.measured or v != 1 for _,t,v,_ in known) or len(p)>1 or len(c)>1
        return [int(self.end is None),*self.key,*limbs(self.measured),int(bool(p)),
                p[0] if p else 0,int(bool(c)),c[0] if c else 0,int(bad),int(closing),
                int(closing and not bad and len(p)==len(c)==1)]

class Run:
    def __init__(self,rx=7,boot=1,previous=None):
        self.binding = (rx,boot)
        self.records, self.scheduled = [], []
        self.slots = [None,None]
        self.received = {}
        self.wm, self.lock = None,False
        before = previous if previous is not None else [rng.getrandbits(32) for _ in range(37)]
        self.out = native(True,before,
                          [rx,boot]+[rng.getrandbits(32) for _ in range(7)])
        assert self.out == [0,0,rx,boot]+[0]*33
    def send(self,kind,week=0,tow=0,t=0,valid=1,rid=0,binding=None):
        sender = self.binding if binding is None else binding
        event = [*sender,kind,week,tow,*limbs(t),valid,rid]
        observed = native(False,self.out,event)
        key = (week,tow)
        last = self.scheduled[-1] if self.scheduled else None
        pending = {e.key:e for e in self.slots if e and e.end is None}
        is_open, is_record = kind == OPEN, kind in (PVT,COV)
        behind = self.wm is not None and t<=self.wm
        ahead = not last or key>last.key
        close = []
        reasons = 0
        if sender != self.binding:
            reasons = 128
        else:
            if is_open and len(pending)==2: reasons |= 2
            if is_open and (not ahead or (last and last.measured>=t) or behind or t+LAG>MAX):
                reasons |= 4
            if kind==THROUGH and self.wm is not None and t<self.wm: reasons |= 8
            if is_record and behind: reasons |= 16
            if is_record and key not in pending and ahead: reasons |= 32
            if kind not in range(1,5) or ((is_open or is_record) and tow>=WEEK): reasons |= 256
            if reasons: self.lock=True
            if not self.lock:
                if is_open:
                    last = Epoch(key,t)
                    self.scheduled.append(last)
                    i = next(i for i,s in enumerate(self.slots) if not s or s.end is not None)
                    self.slots[i] = last
                elif kind==THROUGH:
                    self.wm = t
                    for k,e in pending.items():
                        if t>=e.measured+LAG:
                            close.append(k)
                            e.end = len(self.records)
                else:
                    if key not in pending or t>pending[key].measured+LAG: reasons |= 64
                    self.records.append((key,kind,t,valid,rid))
        if self.lock:reasons |= 1
        slots = [e.snapshot(self.records,e.key in close) if e else [0]*12 for e in self.slots]
        want = [slots[0][-1]+2*slots[1][-1],reasons,*self.binding,int(last is not None),
                *(last.key if last else (0,0)),*limbs(last.measured if last else 0),
                int(self.wm is not None),*limbs(self.wm or 0),*slots[0],*slots[1],int(self.lock)]
        assert observed == want, (self.out,event,observed,want)
        self.out = observed
        for base in (12,24):
            if observed[base+10]:
                k = tuple(observed[base+1:base+3])
                assert k not in self.received
                ids = (observed[base+6],observed[base+8]) if observed[base+11] else None
                self.received[k] = ids
                counts["eligible" if ids else "withheld"] += 1
        return observed[0]
    def mark(self,t):
        return self.send(THROUGH,t=t)

def scheduler():
    report = {}
    for case in json.loads((OUT/"scheduler.json").read_text()):
        run = Run()
        for e in case["expected"]:
            run.send(OPEN,e["week"],e["tow"],e["t"])
        for record in case["records"]:run.send(*record)
        run.mark(case["through"])
        for e in case["expected"]:
            k = (e["week"],e["tow"])
            if e["decision"] == "pending":assert k not in run.received
            else:assert run.received[k] == (tuple(e["ids"]) if e["ids"] else None)
        assert not run.lock
        report[case["name"]] = [e["decision"] for e in case["expected"]]
    return report

def targeted():
    # Retire the lower key, reuse the same slot while the second key is
    # pending, and close both. Report field order, even across GPS rollover.
    a,b,c = (2450,WEEK-200),(2451,0),(2451,200)
    t = 2**32-120000
    r = Run(0,0)
    r.send(OPEN,*a,t)
    r.send(OPEN,*b,t+200000)
    r.send(COV,*b,t+210000,1,0)
    r.send(PVT,*a,t,1,0)
    r.send(COV,*a,t+LAG,1,MASK)
    assert r.mark(t+LAG-1)==0 and not r.received
    assert r.mark(t+LAG)==1 and r.received[a]==(0,MASK)
    r.send(OPEN,*c,t+400000)
    r.send(PVT,*a,t+LAG+1)
    assert r.out[1]==64 and not r.lock
    r.send(PVT,*b,t+300000,1,11)
    r.send(PVT,*c,t+400000,1,22)
    r.send(COV,*c,t+420000,1,33)
    assert r.mark(t+650000)==3 and r.received[b]==(11,0) and r.received[c]==(22,33)
    assert r.mark(t+650000)==0
    r.send(PVT,*b,t+650000)
    assert r.out[1]==17 and r.lock
    assert r.mark(MAX)==0 and r.received[a]==(0,MASK)
    r = Run()
    r.send(OPEN,*a,1)
    r.send(OPEN,*b,2)
    r.send(PVT,*a,5)
    frozen = r.out[12:36]
    r.send(OPEN,*c,3)
    assert r.lock and r.out[1]==3 and r.out[12:36]==frozen
    assert r.mark(MAX)==0 and not r.received
    for kind,w,tow,ts,reason in [(0,0,0,0,257),(MASK,1,1,1,257),(OPEN,1,WEEK,0,257),
                                 (OPEN,0,0,MAX-LAG+1,5),(COV,0,0,0,33)]:
        r=Run()
        r.send(kind,w,tow,ts)
        assert r.lock and r.out[1]==reason
    r=Run()
    r.send(OPEN,MASK,WEEK-1,MAX-LAG)
    r.send(PVT,MASK,WEEK-1,MAX,1,MASK)
    r.send(COV,MASK,WEEK-1,MAX-LAG)
    assert r.mark(MAX)==1
    r.send(OPEN,0,0,0)
    assert r.lock
    for tag,w,tow,ts in [(OPEN,1,9,2000),(OPEN,1,10,2000),(OPEN,1,11,1000),
                          (OPEN,1,12,999),(THROUGH,0,0,899),(PVT,1,10,900)]:
        r=Run()
        r.send(OPEN,1,10,1000)
        r.mark(900)
        r.send(tag,w,tow,ts)
        assert r.lock
    r=Run()
    r.send(OPEN,1,2,0)
    r.send(PVT,1,2,0,2,3)
    r.send(COV,1,2,0,1,2)
    r.mark(LAG)
    assert r.received[(1,2)] is None
    r.send(OPEN,1,2,LAG+1)
    assert r.lock and r.out[1]==5

def restart():
    # Simultaneous faults on a third opening must lock and keep both slots.
    old = Run()
    old.send(OPEN,10,100,1000)
    old.send(PVT,10,100,1001,1,100)
    old.send(OPEN,10,300,201000)
    old.send(OPEN,9,WEEK,999)
    assert old.lock and old.out[1] == 1 | 2 | 4 | 256
    # Reset over the locked memory. Same key and new boot. Neither the old
    # pending PVT nor a later copy from the previous boot may fill this slot.
    r = Run(boot=2,previous=old.out)
    r.send(OPEN,10,100,1000)
    r.send(PVT,10,100,1001,1,100,old.binding)
    assert r.out[1] == 128 and r.out[17] == 0
    r.send(COV,10,100,1100,1,200)
    r.send(THROUGH,t=MAX,binding=old.binding)
    assert r.out[1] == 128 and not r.received
    assert r.mark(MAX) == 0 and r.received == {(10,100): None}
    # Reset during a healthy collection and close an empty epoch after silence.
    active = Run()
    active.send(OPEN,7,0,0)
    active.send(PVT,7,0,0,1,1)
    active.send(COV,7,0,1,1,2)
    clean = Run(boot=3,previous=active.out)
    clean.send(OPEN,7,0,0)
    assert clean.mark(MAX) == 0 and clean.received == {(7,0): None}


def exhaustive():
    # All 0..3-record logs over eight events. Reusing IDs is intentional.
    alphabet=[(PVT,0,1,None),(COV,LAG,1,None),(PVT,-1,1,None),(COV,LAG+1,1,None),
              (COV,20,0,None),(PVT,300,1,(7,2)),(PVT,0,1,(9,1)),(PVT,LAG,1,None)]
    for n in range(4):
        for events in product(alphabet,repeat=n):
            r=Run()
            r.send(OPEN,3,500,1000000)
            for k,d,v,b in events:r.send(k,3,500,1000000+d,v,0,b)
            r.mark(1250000)
            assert not r.lock and len(r.received)==1
            counts["exhaustive_logs"]+=1

def interleavings():
    # One duplicate and one clean adjacent epoch. Include every dispatch
    # order within this batch, all before the same inclusive mark.
    t = 1000000
    a, b = (2450,1000), (2450,1200)
    records = [(PVT,*a,t+220000,1,1), (COV,*a,t+20000,1,0),
               (PVT,*a,t+LAG,1,1), (PVT,*b,t+420000,1,3), (COV,*b,t+220000,1,2)]
    for batch in permutations(records):
        r = Run()
        r.send(OPEN,*a,t)
        r.send(OPEN,*b,t+200000)
        for event in batch:
            r.send(*event)
        assert r.mark(t+200000+LAG) == 2
        assert r.received == {a: None, b: (3,2)} and not r.lock
        counts["interleavings"] += 1


def caller():
    # Require the exact checked bodies and load addresses in the test link.
    names = {"vsim_pair_init": None, "vsim_pair_step": None}
    fixture = regions(OUT/"pair.elf", names)
    linked = regions(OUT/"caller.elf", names)
    for symbol in names:
        assert fixture[symbol][1:3] == linked[symbol][1:3]
    img = Image(OUT/"caller.elf")
    results = {}
    for offset in (249999,250000,250001):
        addr = 0x20000000
        cpu = Machine(img, [(addr,bytes([0xaa])*1744,True,"context")])
        info = cpu.run("pair_caller",[addr,offset],30000)
        assert info["return_words"][0] == 0, (offset,info)
        assert info["function_instructions"]["vsim_pair_init"] == 162
        assert info["function_instructions"]["vsim_pair_step"] == 9*1710
        results[str(offset)] = "pass"
    return results


def long_run():
    # Two live epochs at 5 Hz, 250 ms collection lag. Different incarnations
    # of both slots remain interleaved for a long sequence of reuses.
    r=Run()
    origin=2**32-200001
    events=[]
    for i in range(240):
        t=origin+200000*i
        key=(3011+i//100,(i%100)*200)
        events.append((t-100,0,(OPEN,*key,t)))
        for _ in range(rng.randrange(1,6)):
            d=rng.choice([-1,0,50000,220000,LAG,LAG+1])
            events.append((t+d,1,(rng.choice([PVT,COV]),*key,t+d,rng.choice([1,1,1,0]),rng.getrandbits(32))))
        events.append((t+LAG,2,(THROUGH,0,0,t+LAG)))
    for _,_,event in sorted(events,key=lambda e:e[:2]):r.send(*event)
    assert len(r.received)==240 and not r.lock
    counts["reused_epochs"]=len(r.received)

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable assertions")
    result=scheduler()
    targeted()
    exhaustive()
    interleavings()
    long_run()
    restart()
    abi = caller()
    print(dict(counts), abi)
    (OUT/"tests.json").write_text(json.dumps(dict(calls=dict(counts),imu=result,c_caller=abi),indent=2)+"\n")
