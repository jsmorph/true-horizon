"""Replay an unbounded observation log against the actual linked RV32 instructions."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import json
import struct
import sys

sys.path.insert(0, "vgc/bench")
sys.path.insert(0, "vsim/tools")
from execute import Image, Machine
from image import regions

OUT = Path("build/integrity")
ELF = Image(OUT/"integrity.elf")
MASK, MAX = 2**32-1, 2**64-1
rng = Random(384109)
counts = Counter()
SAMPLE, TICK = 1, 2
ZERO = (0, 0, 0)


def limbs(t):
    assert 0 <= t <= MAX
    return [t & MASK, t >> 32]


def times(c):
    return [w for t in c for w in limbs(t)]


def native(reset, prior, packet):
    address = rng.choice([4, 0x20000000, 2**32-409*4-4])
    words = prior + packet + [rng.getrandbits(32) for _ in range(375)]
    mem = struct.pack("<409I", *words)
    cpu = Machine(ELF, [(address-4, b"0123", False, "below"),
                        (address, mem, True, "context"),
                        (address+len(mem), b"4567", False, "above")])
    name = "vsim_integrity_init" if reset else "vsim_integrity_step"
    result = cpu.run(name, [address], 1586)
    counts[name] += 1
    assert result["instructions"] == (106 if reset else 1586)
    assert result["stack_bytes"] == 0
    assert set(result["access"]) == {"context_read", "context_write"}
    read = lambda offset: cpu.mem(address+4*offset, 4, account=False)
    assert read(-1) == 0x33323130 and read(409) == 0x37363534
    assert read(0) == result["return_words"][0]
    assert [read(i) for i in range(21,34)] == packet
    return [read(i) for i in range(21)]


def adjacent(left, right):
    return left[0]+1 == right[0] and right[1]-left[1] <= 50000


def suffix(records, i):
    n = 0
    for j in range(len(records)-1, 0, -1):
        a,b = records[j-1],records[j]
        if not adjacent(a,b) or a[2][i] != b[2][i]:
            break
        n += 1
    return n


class Run:
    def __init__(self, binding=7, prior=None):
        self.binding = binding
        self.captures, self.records, self.assessed = [], [], []
        self.lock = binding == 0
        if prior is None:
            prior = [rng.getrandbits(32) for _ in range(21)]
        self.out = native(True, prior, [binding]+[rng.getrandbits(32) for _ in range(12)])
        assert self.out == [0,int(self.lock),binding,int(self.lock)] + [0]*17

    def send(self, clock, seq, codes=(101,201,301), kind=SAMPLE, trusted=1, binding=None):
        if isinstance(clock, int):
            clock = (clock,clock,clock)
        if binding is None:
            binding = self.binding
        packet = [binding,kind,trusted,*times(clock),seq,*codes]
        actual = native(False, self.out, packet)
        sample = kind == SAMPLE
        mask = 0
        if not self.binding or self.binding != binding or kind not in (1,2) or (sample and not seq):
            mask |= 2
        if trusted != 1:
            mask |= 4
        if self.captures:
            dt = [n-p for n,p in zip(clock, self.captures[-1])]
            if min(dt) <= 0 or max(dt) > 1000000:
                mask |= 8
            else:
                for i,j,bit in ((0,1,16),(0,2,32),(1,2,64)):
                    if abs(dt[i]-dt[j]) > 200:
                        mask |= bit
        if sample and max(codes) > 65535:
            mask |= 1024
        self.lock |= bool(mask)
        if self.lock:
            mask |= 1
        else:
            self.captures.append(clock)
            last = self.records[-1] if self.records else None
            if last and clock[0]-last[1] > 50000:
                mask |= 512
            if sample:
                rails = [c in (0,65535) for c in codes]
                mask |= sum(int(v) << (i+11) for i,v in enumerate(rails))
                if last and seq <= last[0]:
                    mask |= 128
                    self.assessed.append(None)
                else:
                    if last and seq-last[0] > 1:
                        mask |= 256
                    self.records.append((seq,clock[0],codes))
                    stalled = [suffix(self.records,i) >= 100 for i in range(3)]
                    mask |= sum(int(v) << (i+14) for i,v in enumerate(stalled))
                    self.assessed.append(None if any(rails+stalled) else self.records[-1])

        # Reconstruct qualification from the last two sample verdicts. An
        # intervening tick cannot renew a verdict or repair a broken pair.
        high,at,raw = self.records[-1] if self.records else (0,0,ZERO)
        history = self.assessed
        seeded = bool(not self.lock and history and history[-1] and clock[0]-at <= 50000)
        passing = bool(seeded and len(history)>1 and history[-2] and
                       adjacent(history[-2],history[-1]))
        if not passing and not self.lock:
            mask |= 131072
        old = self.captures[-1] if self.captures else ZERO
        repeat = [min(100,suffix(self.records,i)) for i in range(3)]
        expected = [int(passing),mask,self.binding,int(self.lock),int(bool(self.captures)),
                    *times(old),high,*limbs(at),*raw,*repeat,int(seeded)]
        assert actual == expected, (self.out,packet,actual,expected)
        counts["passing" if passing else "withheld"] += 1
        self.out = actual
        return actual[0]


def clocks():
    trials = 0
    # All 3^3 combinations across the inclusive pairwise boundary.
    for delta in product([1000,1200,1201],repeat=3):
        run = Run()
        base = (2**32-900, 2**41, MAX-1201)
        run.send(base,1)
        result = run.send(tuple(a+d for a,d in zip(base,delta)),2)
        assert result == (max(delta)-min(delta) <= 200)
        trials += 1
    for dt in ((500,500,1000),(200000,1,200000),(1000,1000,-1),
               (1,0,1),(1000000,1000000,1000000),(1000001,1000001,1000001)):
        r = Run()
        r.send(2000,1)
        assert not r.send(tuple(2000+d for d in dt),2)
        assert r.lock == (dt[0] != 1000000)
        if dt == (500,500,1000):
            assert r.out[1] == 1+32+64
        if r.lock:
            assert not r.send(8000,3) and r.lock
    r = Run()
    r.send(MAX-12,1)
    assert r.send(MAX,2)
    assert not r.send(0,3) and r.out[1] == 9
    r = Run()
    r.send(2**32-1,1)
    assert not r.send(2**32+1,2,trusted=0) and r.out[1] == 5
    new = Run(8, r.out)
    assert not new.send(4,1) and new.send(5,2)
    assert not new.send(6,3,binding=7) and new.lock
    # A common rate error lies outside the detector's fault model.
    r = Run()
    r.send(0,1)
    assert r.send(500,2)
    return trials


def stream():
    for binding in (0,1,MASK):
        r = Run(binding)
        assert not r.send(0,1)
        assert r.send(1,2) == bool(binding)
    for seq,codes,kind,valid in [(0,ZERO,1,1),(1,(2,65536,3),1,1),
                                 (1,ZERO,3,1),(0,(MASK,)*3,MASK,2)]:
        r = Run()
        assert not r.send(10,seq,codes,kind,valid) and r.lock
    r = Run()
    r.send(10,1)
    assert r.send(20,2)
    assert r.send(50020,0,(MASK,)*3,TICK)
    assert not r.send(50021,0,kind=TICK) and r.out[1] == 512+131072
    assert not r.send(50022,3) and r.out[17:20] == [0,0,0]
    assert r.send(50023,4)
    assert not r.send(50024,4,(200,201,202)) and r.out[11] == 4
    assert not r.send(50025,5) and r.send(50026,6)
    assert not r.send(50027,9) and r.out[1] == 256+131072
    assert r.send(50028,10)
    assert not r.send(50029,8) and r.out[11] == 10
    r = Run()
    r.send(10,MASK-1)
    assert r.send(11,MASK)
    assert not r.send(12,1) and r.out[11] == MASK and r.out[1] & 128
    assert not r.send(13,0) and r.lock
    for axis,code in product(range(3),(0,1,65534,65535)):
        r = Run()
        r.send(0,1)
        raw = [500]*3
        raw[axis] = code
        assert r.send(50000,2,raw) == (code not in (0,65535))
        assert bool(r.out[1] & (2048 << axis)) == (code in (0,65535))
        if code in (0,65535):
            assert not r.send(50001,3) and r.send(50002,4)
    r = Run()
    r.send(0,1)
    assert r.send(40000,2)
    assert not r.send(90001,3,(0,65535,0)) and r.out[1] == 131072+512+7*2048
    assert not Run(9,r.out).send(0,1)


def scenarios():
    host = (OUT/"horizon.txt").read_text().splitlines()
    assert host[0] == "RefJumped" and host[-1] == "single-axis-unflagged"
    assert len(host) == 323
    # Exercise the same report changes as checks/Sensors.cpp. Horizon needs
    # all six to repeat. A single monitored unchanged axis suffices here.
    r = Run()
    for i,line in enumerate(host[1:-1]):
        index,stock = map(int,line.split())
        assert i == index
        assert stock == (100 <= i < 110 or 210 <= i < 215 or i >= 315)
        result = r.send(10000*i,i+1,(1,2+int(i>=110),3))
        assert result == (1 <= i < 100)
        assert r.out[18] == min(100, i if i<110 else i-110)

    # Run each axis in isolation. Simulated temperature correction changes
    # every time. The frozen code supplied to the monitor remains identical.
    onset = {}
    for axis,period in enumerate((10000,5000,15000)):
        r = Run()
        corrected = set()
        for i in range(121):
            raw = [500+i,700-i,900+i]
            raw[axis] = 42
            corrected.add(raw[axis] - (i-60)/256)
            assert r.send(period*i,i+1,raw) == (1 <= i < 100)
            assert r.out[17+axis] == min(i,100)
            if i>=100:
                assert r.out[1] == 131072+(16384 << axis)
            if i==100:
                onset["XYZ"[axis]] = period*i
        assert len(corrected) == 121
        assert not r.send(121*period,122,(10,20,30))
        assert r.send(122*period,123,(11,21,31))
    # The same quantized values can reflect a healthy stationary sensor
    # or a frozen register. Alternating noise can conceal the latter.
    stationary = Run()
    noisy = Run()
    nuisance = missed = 0
    for i in range(121):
        t = 10000*i
        fixed = stationary.send(t,i+1,(32768,32768,32768))
        hidden = noisy.send(t,i+1,(32768+i%2,200+i,250+i))
        if i>=100:
            nuisance += 1-fixed
            missed += hidden
    assert nuisance == missed == 21
    # A replay just below threshold must neither trip nor reset the count.
    r = Run()
    for i in range(100):
        r.send(i*1000,i+1)
    r.send(99100,100,(999,999,999))
    assert r.out[17:20] == [99]*3 and r.out[1] == 131072+128
    assert not r.send(100000,101) and r.out[1] == 131072+7*16384
    return dict(horizon_clock=host[0], vsim_disagree=["A-R","B-R"],
                horizon_single_axis=host[-1], single_axis_detection_us=onset,
                stationary_withheld_of_21=nuisance, noisy_freeze_passed_of_21=missed)


def exhaustive():
    # All 0..3 transitions over seven classes following a genuine baseline.
    n = 0
    for length in range(4):
        for script in product(range(7),repeat=length):
            r = Run()
            t = 2**32-50001
            seq = 1
            r.send(t,seq)
            for kind in script:
                t += 50001 if kind==5 else 10000
                if kind == 4:
                    r.send(t,0,kind=TICK)
                else:
                    seq += 0 if kind==1 else 2 if kind==2 else 1
                    r.send(t,seq,(0,88,99) if kind==3 else (44,55,66),trusted=int(kind!=6))
            n += 1
    assert n == 400
    return n


def caller():
    names = {"vsim_integrity_init": None, "vsim_integrity_step": None}
    fixture = regions(OUT/"integrity.elf", names)
    linked = regions(OUT/"caller.elf", names)
    for symbol in names:
        assert fixture[symbol][1:3] == linked[symbol][1:3]
    addr = 0x20000000
    cpu = Machine(Image(OUT/"caller.elf"),[(addr,bytes([0xaa])*1636,True,"context")])
    info = cpu.run("integrity_caller",[addr],220000)
    assert info["return_words"][0] == 0, info
    used = info["function_instructions"]
    assert used["vsim_integrity_init"] == 106 and used["vsim_integrity_step"] == 105*1586
    return 106


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    trials = clocks()
    stream()
    observed = scenarios()
    logs = exhaustive()
    calls = caller()
    result = dict(oracle=dict(counts), clock_grid=trials, short_histories=logs,
                  compiled_c_calls=calls, scenarios=observed)
    print(result)
    (OUT/"tests.json").write_text(json.dumps(result,indent=2)+"\n")
