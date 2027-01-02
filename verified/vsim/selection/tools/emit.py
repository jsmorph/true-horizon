"""Generate proposed RV32 operations. Lean checks the transition and final link."""
from pathlib import Path
import json
import sys

sys.path.insert(0, "vsim/tools")
import circuit as c
from circuit import at, begin, build, let, lit, T

c.ROOT = Path("build/rv32/vsim/selection")


def initial():
    begin(79)
    bad = at(25).eq(0)
    for i in range(26,31):
        bad = bad | at(i).eq(0)
        for j in range(26,i):
            bad = bad | at(i).eq(at(j))
    return build("SelectionInit", [0,bad,0,0,0,0,bad,at(25),0,0,0,
                                   *map(at,range(26,31))]+[0]*9, reuse=True)


def step():
    begin(79)
    now = T(27)
    basis = at(30)
    lock = let("lock", ~at(6).eq(0) | ~at(25).eq(at(7)) | at(26).eq(0) |
               ~at(26).eq(at(8)+1) | now.lt(T(9)) | ~at(29).eq(1) | ~basis.lt(4))
    limit = T(9).plus(500000)
    missed = let("missed", ~limit.lt(T(9)) & limit.lt(now) & ~at(8).eq(0))
    def use(i, role):
        j = 49+5*i
        return let("dep"+str(i), at(j).eq(1) & at(j+1).eq(at(role)) & at(j+2).eq(3) &
                   at(j+3).eq(now.lo) & at(j+4).eq(now.hi))
    deps = [use(i,role) for i,role in enumerate([11,12,15,13,14,15])]
    def valid(j, maximum, width):
        return ~at(j+1).lt(at(j)) & ~lit(maximum).lt(at(j+1)) & ~lit(width).lt(at(j+1)-at(j))
    def lane(i):
        j = 31+9*i
        def bind(name,v):
            return let(name+str(i),v)
        epoch,repair,pred,mode,update = map(at,range(j,j+5))
        newer = bind("newer", at(16+i).lt(epoch))
        aligned = bind("aligned", (newer & repair.eq(1)) |
                       (at(18+i).eq(1) & epoch.eq(at(16+i)) & repair.eq(0) & ~missed))
        bundle = bind("bundle", mode.eq(2).choose(update,pred))
        receipts = bind("receipts", deps[i*3] & deps[i*3+1] & (~mode.eq(2) | deps[i*3+2]))
        trained = bind("trained", ~lock & ~basis.eq(2+i) & aligned & receipts &
                       mode.lt(3) & ~bundle.eq(0))
        narrow = bind("narrow", valid(j+5,36000,400) & valid(j+7,18000,200))
        return newer, bundle, trained, narrow, bind("usable",trained & narrow)
    na,aid,ta,ua,a = lane(0)
    nb,bid,tb,ub,b = lane(1)
    both = let("dual", a & b)
    def outside(j,d,definite):
        k = 1 if definite else 0
        return (at(j+k)+d).lt(at(j+10-k)) | (at(j+9+k)+d).lt(at(j+1-k))
    far = let("far", both & basis.eq(1) & (outside(36,800,True) | outside(38,400,True)))
    agree = let("agree", both & basis.eq(1) & ~(outside(36,800,False) | outside(38,400,False)))
    uncertain = let("uncertain",both & ~far & ~agree)
    unresolved = let("unresolved",far | uncertain | (at(20).eq(1) & ~agree & basis.lt(2)))
    backup = let("backup",at(21).eq(1))
    run = let("run",backup & agree)
    carry = let("carry",run & at(22).eq(1) & ~na & ~nb)
    due = T(23).plus(3000000)
    wait = let("wait",run & ~(carry & ~due.lt(T(23)) & ~now.lt(due)))
    chooseA = let("chooseA",a & ~unresolved & ~wait)
    chooseB = let("chooseB",b & ~unresolved & ~chooseA)
    def chosen(u,v):
        return chooseA*u + chooseB*v
    flags = [lock,missed,~ta,~tb,~ua,~ub,far,uncertain,unresolved,wait,
             basis.eq(2),basis.eq(3),~deps[0],~deps[1],~deps[3],~deps[4],
             at(34).eq(2)&~deps[2],at(43).eq(2)&~deps[5]]
    mask = flags[0]
    for i,bit in enumerate(flags[1:],1):
        mask = mask | (bit*(1<<i))
    return build("SelectionStep", [
        chooseA | chooseB*2, mask, chosen(aid,bid),chosen(at(31),at(40)),
        chosen(at(34),at(43)),agree | far*2 | uncertain*4,lock,at(7),at(26),
        *now.words(),*map(at,range(11,16)),na.choose(at(31),at(16)),nb.choose(at(40),at(17)),
        ta,tb,unresolved,chooseB | (backup & ~chooseA),wait,
        *T(23).choose(carry,now).words()], reuse=True)


if __name__ == "__main__":
    Path("build/selection/catalog.json").write_text(json.dumps(dict(init=initial(),step=step())))
