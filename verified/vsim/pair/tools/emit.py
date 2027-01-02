"""Schedule the two-slot native implementation. The specification is in Spec.lean."""
import sys
sys.path.insert(0,"vsim/tools")
import circuit as c
from circuit import at, begin, build, let, T
from pathlib import Path
import json

c.ROOT=Path("build/rv32/vsim/pair")
def initial():
    begin(46)
    return build("PairInit",[0,0,at(37),at(38)]+[0]*33)

def step():
    begin(46)
    rx,boot,tag,week,tow=map(at,range(37,42))
    t=T(42)
    mine=let("mine",rx.eq(at(2))&boot.eq(at(3)))
    arm=let("arm",tag.eq(1))
    part=let("part",tag.eq(2)|tag.eq(3))
    mark=let("mark",tag.eq(4))
    later=let("later",at(5).lt(week)|(at(5).eq(week)&at(6).lt(tow)))
    due=t.plus(250000).bind("due")
    seen=let("seen",at(9).eq(1))
    stale=let("stale",seen&~T(10).lt(t))
    laterKey=let("future",~at(4).eq(1)|later)
    monotone=let("monotone",~at(4).eq(1)|T(7).lt(t))
    active,hit,late={},{},{}
    for i in (12,24):
        active[i]=let(f"busy{i}",at(i).eq(1))
        hit[i]=let(f"hit{i}",active[i]&week.eq(at(i+1))&tow.eq(at(i+2)))
        late[i]=let(f"late{i}",T(i+3).plus(250000).lt(t))
    found=let("found",hit[12]|hit[24])
    overflow=let("overflow",arm&active[12]&active[24])
    order=let("order",arm&(~laterKey|~monotone|stale|due.lt(t)))
    regress=let("regress",mark&seen&t.lt(T(10)))
    breach=let("breach",part&stale)
    unarmed=let("unarmed",part&~found&laterKey)
    invalid=let("invalid",~(arm|part|mark)|((arm|part)&~tow.lt(604800000)))
    lock=let("lock",~at(36).eq(0)|(mine&(overflow|order|regress|breach|unarmed|invalid)))
    ok=let("ok",mine&~lock)
    opened=let("opened",ok&arm)
    advance=let("advanceMark",ok&mark)
    ignored=let("ignored",part&(~found|(hit[12]&late[12])|(hit[24]&late[24])))
    reasons=let("reasons",lock|((mine&overflow)*2)|((mine&order)*4)|((mine&regress)*8)|
        ((mine&breach)*16)|((mine&unarmed)*32)|((ok&ignored)*64)|((~mine)*128)|((mine&invalid)*256))
    common=[reasons,at(2),at(3),opened.choose(1,at(4)),opened.choose(week,at(5)),
            opened.choose(tow,at(6)),*t.choose(opened,T(7)).words(),advance.choose(1,at(9)),
            *t.choose(advance,T(10)).words()]
    def lane(i):
        def var(k,w):return let(k+str(i),w)
        allocate=var("alloc",opened&(~active[12] if i==12 else active[12]))
        finish=var("finish",advance&active[i]&~t.lt(T(i+3).plus(250000)))
        record=var("record",ok&part&hit[i]&~late[i])
        early=var("early",t.lt(T(i+3)))
        p=var("pvt",at(i+5).eq(1))
        q=var("cov",at(i+7).eq(1))
        isP=var("isP",tag.eq(2))
        bad=var("bad",record&(early|~at(44).eq(1)|(isP&p)|(~isP&q)))
        keepP=var("takeP",record&~early&isP&~p)
        keepC=var("takeC",record&~early&~isP&~q)
        deliver=var("deliver",finish&p&q&at(i+9).eq(0))
        def setField(test,n,value=1):
            return allocate.choose(0,test.choose(value,at(i+n)))
        return [allocate.choose(1,finish.choose(0,at(i))),
                allocate.choose(week,at(i+1)),allocate.choose(tow,at(i+2)),
                *t.choose(allocate,T(i+3)).words(),
                setField(keepP,5),setField(keepP,6,at(45)),
                setField(keepC,7),setField(keepC,8,at(45)),
                setField(bad,9),finish,deliver]
    a,b=lane(12),lane(24)
    return build("PairStep",[a[-1]|(b[-1]*2),*common,*a,*b,lock])

if __name__=="__main__":
    Path("build/pair/catalog.json").write_text(json.dumps(dict(init=initial(),step=step())))
