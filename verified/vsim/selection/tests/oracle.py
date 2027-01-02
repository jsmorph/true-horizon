"""Replay a source-selection log against the actual linked RV32 instructions."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random
import json
import struct
import sys

sys.path.insert(0, "vgc/bench")
sys.path.insert(0, "vsim/tools")
from execute import Image, Machine
from image import regions

OUT = Path("build/selection")
ELF = Image(OUT/"selection.elf")
MASK, MAX = 2**32-1, 2**64-1
rng = Random(384109)
counts = Counter()
SESSIONS = (11, 12, 13, 14, 15)
ROLES = (0, 1, 4, 2, 3, 4)


def limbs(t):
    assert 0 <= t <= MAX
    return [t & MASK, t >> 32]


def native(reset, prior, packet):
    address = rng.choice([4, 0x20000000, 2**32-119*4-4])
    words = prior + packet + [rng.getrandbits(32) for _ in range(40)]
    mem = struct.pack("<119I", *words)
    cpu = Machine(ELF, [(address-4, b"0123", False, "below"),
                        (address, mem, True, "context"),
                        (address+len(mem), b"4567", False, "above")])
    name = "vsim_selection_init" if reset else "vsim_selection_step"
    result = cpu.run(name, [address], 1914)
    counts[name] += 1
    assert result["instructions"] == (322 if reset else 1914)
    assert result["stack_bytes"] == 0
    assert set(result["access"]) == {"context_read", "context_write"}
    read = lambda offset: cpu.mem(address+4*offset, 4, account=False)
    assert read(-1) == 0x33323130 and read(119) == 0x37363534
    assert read(0) == result["return_words"][0]
    assert [read(i) for i in range(25,79)] == packet
    return [read(i) for i in range(25)]


def caller():
    names = {"vsim_selection_init": None, "vsim_selection_step": None}
    fixture = regions(OUT/"selection.elf", names)
    linked = regions(OUT/"caller.elf", names)
    for symbol in names:
        assert fixture[symbol][1:3] == linked[symbol][1:3]
    addr = 0x20000000
    cpu = Machine(Image(OUT/"caller.elf"),[(addr,bytes([0xaa])*476,True,"context")])
    info = cpu.run("selection_caller",[addr],220000)
    assert info["return_words"][0] == 0, info
    used = info["function_instructions"]
    assert used["vsim_selection_init"] == 322 and used["vsim_selection_step"] == 11*1914
    return 12


def lane(i, epoch=1, realign=0, mode=0, bank=(18000,18000), pitch=(9000,9000)):
    return [epoch,realign,101+i,mode,201+i,*bank,*pitch]


def reports(t, mask=63):
    return [[(mask >> j) & 1, SESSIONS[r], 3, *limbs(t)] for j,r in enumerate(ROLES)]


def residual(a,b):
    # Endpoints suffice for the maximum. Distance is zero for intersecting intervals.
    return max(0,max(a[0],b[0])-min(a[1],b[1])), max(abs(u-v) for u in a for v in b)


class Run:
    def __init__(self, binding=7, sessions=SESSIONS):
        self.binding, self.sessions = binding, sessions
        self.lock = not binding or 0 in sessions or len(set(sessions)) != 5
        self.history = []
        self.continuous = [False,False]
        self.blocked = self.backup = False
        self.streak = []
        self.out = native(True, [rng.getrandbits(32) for _ in range(25)],
                          [binding,*sessions]+[rng.getrandbits(32) for _ in range(48)])
        assert self.out == [0,self.lock,0,0,0,0,self.lock,binding,0,0,0,*sessions]+[0]*9

    def send(self,t=0,a=None,b=None,basis=1,mask=63,ports=None,clock=1,serial=None,binding=None):
        if serial is None:
            serial = len(self.history)+1
        if binding is None:
            binding = self.binding
        if ports is None:
            ports = reports(t,mask)
        sources = [v if v is not None else lane(i,realign=int(not self.history))
                   for i,v in enumerate((a,b))]
        packet = [binding,serial,*limbs(t),clock,basis,*sources[0],*sources[1],*sum(ports,[])]
        actual = native(False,self.out,packet)
        last = self.history[-1][0] if self.history else t
        gap = t-last > 500000
        self.lock |= binding != self.binding or serial != len(self.history)+1 or t < last or \
                     clock != 1 or basis not in range(4)
        passed = [p == [1,self.sessions[r],3,*limbs(t)] for p,r in zip(ports,ROLES)]
        high,ids,valid,width = [],[],[],[]
        for i,v in enumerate(sources):
            epoch,repair,pred,mode,update = v[:5]
            prior = max([z[1][i][0] for z in self.history]+[0])
            high.append(max(prior,epoch))
            ids.append(update if mode == 2 else pred)
            if repair:
                chain = repair == 1 and epoch > prior
            else:
                chain = self.continuous[i] and epoch == prior and not gap
            k = 3*i
            needs = passed[k:k+2+int(mode == 2)]
            self.continuous[i] = bool(not self.lock and basis != 2+i and chain and all(needs)
                                      and mode in (0,1,2) and ids[i])
            width.append(0 <= v[6]-v[5] <= 400 and v[6] <= 36000 and
                         0 <= v[8]-v[7] <= 200 and v[8] <= 18000)
            if width[i] and self.continuous[i]:
                valid.append(i)
        cmp = 0
        if len(valid) == 2:
            cmp = 4
            if basis == 1:
                lo,hi = residual(sources[0][5:7],sources[1][5:7])
                p,q = residual(sources[0][7:],sources[1][7:])
                if lo > 800 or p > 400:
                    cmp = 2
                elif hi <= 800 and q <= 400:
                    cmp = 1
            self.blocked = cmp != 1
        elif basis in (2,3):
            self.blocked = False
        if not self.backup or cmp != 1 or any(v[1] for v in sources):
            self.streak.clear()
        if self.backup and cmp == 1:
            self.streak.append(t)
        since = self.streak[0] if self.streak else t
        wait = bool(self.streak and t-since < 3000000)
        if not wait:
            self.streak.clear()
        if valid and not self.blocked:
            i = 1 if wait else valid[0]
            self.backup = i == 1
            choice = [i+1,ids[i],sources[i][0],sources[i][3]]
        else:
            choice = [0]*4
        flags = [self.lock,gap,not self.continuous[0],not self.continuous[1],not width[0],
                 not width[1],cmp==2,cmp==4,self.blocked,wait,basis==2,basis==3,
                 *(not passed[i] for i in (0,1,3,4)),
                 *(sources[i][3]==2 and not passed[3*i+2] for i in (0,1))]
        reasons = sum(v << j for j,v in enumerate(flags))
        expected = [choice[0],reasons,*choice[1:],cmp,self.lock,self.binding,serial,*limbs(t),
                    *self.sessions,*high,*self.continuous,self.blocked,self.backup,wait,*limbs(since)]
        assert actual == expected, (len(self.history),self.out,packet,expected,actual)
        self.history.append((t,sources))
        self.out = actual
        return actual[0]


def dependencies():
    n = 0
    for mode_a,mode_b,mask in product(range(3),range(3),range(64)):
        r = Run()
        a = lane(0,realign=1,mode=mode_a)
        b = lane(1,realign=1,mode=mode_b)
        got = r.send(a=a,b=b,mask=mask)
        req_a,req_b = (7 if mode_a == 2 else 3),(56 if mode_b == 2 else 24)
        assert got == (1 if mask & req_a == req_a else 2 if mask & req_b == req_b else 0)
        n += 1
    for p,j in product(range(6),range(5)):
        ports = reports(MAX)
        ports[p][j] ^= 2
        assert Run().send(MAX,lane(0,1,1,2),lane(1,1,1,2),ports=ports) == (2 if p < 3 else 1)
    return n


def continuity():
    r = Run()
    assert r.send() == 1
    assert r.send(1,mask=62) == 2
    assert r.send(2) == 2
    assert r.send(3,mask=0) == 0
    assert r.send(4,a=lane(0,1,1)) == 0
    assert r.send(5,a=lane(0,2,1)) == 1
    assert r.send(6,a=lane(0,1,1)) == 0
    assert r.send(7,a=lane(0,MASK,1)) == 1
    assert r.send(8,a=lane(0,0,1)) == 0
    r = Run()
    assert r.send() == 1 and r.send(500000) == 1 and r.send(1000001) == 0
    assert r.send(1000002,a=lane(0,2,1),b=lane(1,2,1)) == 1
    for end in (2**32+1,MAX):
        r = Run()
        first = end-3000000
        assert r.send(first-1,mask=60) == 2
        for dt in [0,500000,1000000,1500000,2000000,2500000,2999999,3000000]:
            assert r.send(first+dt,a=lane(0,2,int(dt==0))) == (2 if dt < 3000000 else 1)
    r = Run()
    assert r.send(MAX-500001,mask=60) == 2
    assert r.send(MAX-500000,a=lane(0,2,1)) == 2
    assert r.send(MAX,a=lane(0,2)) == 2
    # Either alignment changing restarts the timer. Loss of B has no return delay.
    r = Run()
    assert r.send(mask=62) == 2
    for j in range(12):
        assert r.send(j*500000+1,lane(0,2,int(j==0)),lane(1,1+(j>=5),int(j==5))) == (2 if j<11 else 1)
    assert r.send(5500002,a=lane(0,2),b=lane(1,2),mask=60) == 2
    assert r.send(5500003,a=lane(0,3,1),b=lane(1,2)) == 2
    assert r.send(5500004,a=lane(0,3),b=lane(1,2),mask=7) == 1


def boundaries():
    for k,top,width,d in ((5,36000,400,800),(7,18000,200,400)):
        for lo,hi,expected in ((0,0,1),(top-width,top,1),(0,width+1,0),(top,top+1,0),
                               (1,0,0),(0,MASK,0),(MASK,MASK,0)):
            a = lane(0,1,1)
            a[k:k+2] = [lo,hi]
            assert Run().send(a=a,mask=7) == expected
        for lo,hi,cmp in ((d-1,d,1),(d,d+1,4),(d+1,d+1,2)):
            for i in range(2):
                v = [lane(0,1,1),lane(1,1,1)]
                v[i][k:k+2] = [0,0]
                v[1-i][k:k+2] = [lo,hi]
                r = Run()
                assert r.send(0,*v) == int(cmp == 1)
                assert r.out[5] == cmp
    r = Run()
    assert r.send(basis=0) == 0 and r.out[5] == 4
    assert not r.send(1,mask=7)
    assert r.send(2,basis=3,mask=7) == 1
    # A wide interval blocks publication without breaking propagation.
    r = Run()
    assert r.send(a=lane(0,1,1,bank=(18000,18401))) == 2
    assert r.send(1,mask=7) == 1
    r = Run()
    assert not r.send(b=lane(1,1,1,pitch=(12000,12000)))
    assert r.send(1) == 1
    assert r.send(2,basis=2) == 2
    assert not r.send(3,mask=7)
    assert r.send(4,lane(0,2,1),mask=7) == 1


def malformed():
    for j in range(5):
        sessions = list(SESSIONS)
        sessions[j] = 0
        assert not Run(sessions=sessions).send()
    for i,j in combinations(range(5),2):
        sessions = list(SESSIONS)
        sessions[i] = sessions[j]
        assert not Run(sessions=sessions).send()
    assert not Run(binding=0).send()
    for corrupt in [dict(clock=0),dict(clock=2),dict(serial=0),dict(serial=3),
                    dict(binding=8),dict(basis=4),dict(basis=MASK)]:
        r = Run()
        assert not r.send(**corrupt)
        assert not r.send(1,lane(0,2,1),lane(1,2,1)) and r.out[6] == 1
    for j,err in ((0,0),(1,2),(2,0),(3,3),(3,MASK),(4,0)):
        a = lane(0,1,1,2 if j==4 else 0)
        a[j] = err
        assert Run().send(a=a) == 2
    r = Run()
    assert r.send(2**32) == 1 and not r.send(2**32-1) and not r.send(2**32+1)
    # Exercise the unreachable-in-a-short-run serial ceiling directly.
    prior = Run().out
    prior[8] = MASK
    packet = [7,0,0,0,1,1,*lane(0,1,1),*lane(1,1,1),*sum(reports(0),[])]
    y = native(False,prior,packet)
    assert y[0:7] == [0,13,0,0,0,0,1]


def histories():
    # Every script of three follow-up events over these six classes.
    n = 0
    for script in product(range(6),repeat=3):
        r = Run()
        r.send()
        for j,kind in enumerate(script,1):
            options = ({},dict(mask=60),dict(mask=7),dict(basis=2),
                       dict(b=lane(1,bank=(20500,20500))),
                       dict(a=lane(0,j+1,1),b=lane(1,j+1,1)))
            r.send(10000*j,**options[kind])
        n += 1
    return n


def horizon():
    observed = (OUT/"horizon.txt").read_text().splitlines()
    assert observed == ["5000 pod level disagree","5020 pod level alone"]
    r = Run()
    for i in range(252):
        b = lane(1,realign=int(i==0),bank=(20500,20500))
        assert r.send((10000+20*i)*1000,b=b,mask=63 if i<251 else 7) == 0
        assert r.out[5] == (2 if i<251 else 0) and r.out[20] == 1
    assert r.send(15040000,mask=7,basis=3) == 1
    return dict(horizon=observed, selector=["withhold","withhold"],
                independent_exclusion_of_b="release A")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    calls = caller()
    continuity()
    boundaries()
    malformed()
    masks = dependencies()
    scripts = histories()
    example = horizon()
    result = dict(oracle=dict(counts), port_mode_combinations=masks, corrupted_report_fields=30,
                  three_event_scripts=scripts, compiled_c_calls=calls, comparison=example)
    print(result)
    (OUT/"tests.json").write_text(json.dumps(result,indent=2)+"\n")
