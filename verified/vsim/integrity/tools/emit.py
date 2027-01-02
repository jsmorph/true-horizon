"""Propose a straight-line RV32 implementation of the integrity transition."""
import json
from pathlib import Path
import sys

sys.path.insert(0, "vsim/tools")
import circuit as c
from circuit import T, at, begin, build, let

c.ROOT = Path("build/rv32/vsim/integrity")


def reset():
    begin(34)
    return build("IntegrityInit", [0, at(21).eq(0), at(21), at(21).eq(0)] + [0]*17)


def past(old, now, limit):
    end = old.plus(limit)
    return ~end.lt(old) & end.lt(now)


def step():
    begin(34)
    sample = let("sample", at(22).eq(1))
    tick = let("tick", at(22).eq(2))
    raw = [at(i) for i in range(31,34)]
    headerBad = let("headerBad", at(2).eq(0) | ~at(21).eq(at(2)) | ~(sample | tick) |
               (sample & at(30).eq(0)))
    malformed = let("malformed", sample & (~raw[0].lt(65536) | ~raw[1].lt(65536) |
                                           ~raw[2].lt(65536)))
    missing = let("missing", ~at(23).eq(1))
    seen = let("seen", at(4).eq(1))
    old = [T(i) for i in (5,7,9)]
    now = [T(i) for i in (24,26,28)]
    valid = [let("valid"+str(i), a.lt(b) & ~past(a,b,1000000))
             for i,(a,b) in enumerate(zip(old,now))]
    interval = let("interval", seen & ~(valid[0] & valid[1] & valid[2]))
    dt = [b.lo-a.lo for a,b in zip(old,now)]
    def skew(i,j):
        a,b = dt[i],dt[j]
        return let(f"skew{i}{j}", seen & ~interval & ((a+200).lt(b) | (b+200).lt(a)))
    ab, ar, br = skew(0,1), skew(0,2), skew(1,2)
    lock = let("lock", ~at(3).eq(0) | headerBad | malformed | missing | interval | ab | ar | br)
    ok = let("ok", ~lock)
    prior = let("prior", ~at(11).eq(0))
    expired = let("expired", ok & prior & past(T(12),now[0],50000))
    fresh = let("fresh", ok & sample & at(11).lt(at(30)))
    replay = let("replay", ok & sample & ~fresh)
    gap = let("gap", fresh & prior & ~at(30).eq(at(11)+1))
    contiguous = let("contiguous", fresh & prior & ~gap & ~expired)
    clipped, repeated, counts = [], [], []
    for i,r in enumerate(raw):
        clipped.append(let(f"clip{i}", ok & sample & (r.eq(0) | r.eq(65535))))
        n = at(17+i)
        same = let(f"same{i}", contiguous & r.eq(at(14+i)))
        count = let(f"count{i}", fresh.choose(same.choose(n.lt(100).choose(n+1,100),0),n))
        counts.append(count)
        repeated.append(let(f"repeat{i}", fresh & count.eq(100)))
    clean = let("clean", fresh & ~(clipped[0] | clipped[1] | clipped[2] |
                                  repeated[0] | repeated[1] | repeated[2]))
    hold = let("hold", ok & tick & ~expired)
    ready = let("ready", (hold & at(0).eq(1)) | (clean & contiguous & at(20).eq(1)))
    seed = let("seed", clean | (hold & at(20).eq(1)))
    flags = [lock, headerBad, missing, interval, ab, ar, br, replay, gap, expired, malformed,
             *clipped, *repeated, ok & ~ready]
    mask = flags[0]
    for i, f in enumerate(flags[1:],1):
        mask = mask | (f * (1 << i))
    clocks = [v for a,b in zip(old,now) for v in b.choose(ok,a).words()]
    return build("IntegrityStep", [ready, mask, at(2), lock, ok.choose(1,at(4)),
                  *clocks, fresh.choose(at(30),at(11)), *now[0].choose(fresh,T(12)).words(),
                  *(fresh.choose(r,at(14+i)) for i,r in enumerate(raw)), *counts, seed])


if __name__ == "__main__":
    Path("build/integrity/catalog.json").write_text(json.dumps(dict(init=reset(),step=step())))
