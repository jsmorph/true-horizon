from circuit import *

def init():
    begin(41)
    return build('Init',[0,0,at(18)]+[0]*15)

def monitor():
    begin(41)
    # One invocation handles an observation, time/evidence tick, or use request.
    sess,serial=at(2),at(3)
    prev,seq,last,upper,limit,gen,mode,locked = T(4),at(6),T(7),T(9),T(11),at(13),at(14),at(15)
    first=T(16)
    sid,tag,ev,now,clock,live=at(18),at(19),at(20),T(21),at(23),at(24)
    which,lo,hi,arr,until=at(25),T(26),T(28),T(30),T(32)
    rs,rg,rseq,issued,expires=at(34),at(35),at(36),T(37),T(39)
    new=let('sample',tag.eq(1))
    use=let('query',tag.eq(3))
    identity=let('identity',sess.eq(sid)&~sess.eq(0)&ev.eq(serial+1)&~ev.eq(0))
    timeOK=let('clockOK',clock.eq(1)&~now.lt(prev))
    lock=let('lock',~locked.eq(0)|~identity|~timeOK|~(new|tag.eq(2)|use))
    good=let('passLive',live.eq(1)&~lock)
    gap=last.plus(500000).bind('gap')
    current=let('current',(mode.eq(1)|mode.eq(2))&now.lt(limit)&~gap.lt(last)&~gap.lt(now))
    liveRun=let('liveRun',current&good)
    ordered=let('ordered',seq.lt(which)&(seq.eq(0)|upper.lt(lo)))
    width=lo.plus(50000).bind('width')
    end=lo.plus(1500000).bind('ageEnd')
    freshEnd=end.choose(end.lt(until),until).bind('bound')
    dates=let('dates',~hi.lt(lo)&~arr.lt(hi)&~now.lt(arr)&~width.lt(lo)&~width.lt(hi)&~end.lt(lo)&now.lt(freshEnd))
    passed=let('passed',new&good&ordered&dates)
    cont=let('cont',liveRun&which.eq(seq+1))
    dwell=first.plus(200000).bind('dwell')
    ready=let('ready',cont&(~dwell.lt(first)&~lo.lt(dwell)))
    oldOK=let('oldOK',liveRun&mode.eq(2))
    permit=let('admit',passed&ready)
    keep=let('keep',~new&liveRun)
    valid=let('valid',rs.eq(sess)&rg.eq(gen)&~rseq.eq(0)&~seq.lt(rseq)&~now.lt(issued)&now.lt(expires))
    allowed=let('allowed',permit|(use&oldOK&valid))
    # Session generation equals the serial of the first qualified observation.
    generation=let('generation',permit.choose(oldOK.choose(gen,ev),keep.choose(gen,0)))
    nextMode=let('nextMode',passed.choose(ready.choose(2,1),keep.choose(mode,3)))
    high=let('high',(new&seq.lt(which)).choose(which,seq))
    why=let('why',lock|((~live.eq(1))*2)|((new&~ordered)*4)|((new&~dates)*8)|
             ((~new&~current)*16)|(nextMode.eq(1)*32)|((use&~valid)*64))
    return build('Gate',[allowed,why,sess,ev,*now.words(),high,
                          *lo.choose(passed,last).words(),*hi.choose(passed,upper).words(),
                          *freshEnd.choose(passed,limit).words(),generation,nextMode,lock,
                          *hi.choose(passed&~cont,first).words()])

if __name__=='__main__':
    catalog={'Init':init(),'Gate':monitor()}
    Path('build/vsim/catalog.json').write_text(json.dumps(catalog,indent=2))
