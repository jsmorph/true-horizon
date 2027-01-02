"""Decision evidence, not a statement about actual reach or display pixels."""
import json
from pathlib import Path
from collections import namedtuple

out=Path("build/vsim")
def load(name):
    log=(out/(name+".log")).read_text()
    if "Every flight flew as it should." not in log: raise ValueError(name)
    lines=log.splitlines()
    flips=[s.split()[1:] for s in lines if s.startswith('FLIP ')]
    for _,airport,margin,lower in flips:
        assert airport=='KBFI' and float(margin)>=0>float(lower)
    return lines,flips

if not __debug__: raise RuntimeError("Enable assertions")
stock,raw=load("stock")
lines,vgc=load("flight")
assert "DELAYED A withheld, B permitted" in lines
assert len(raw)==14 and len(vgc)==13
assert len({x[0] for x in raw})==14 and len({x[0] for x in vgc})==13
Frame=namedtuple("Frame","ms high doubt want known submit use evidence mode reasons lock vgc wrong disagree")
rows=[Frame(*map(int,s.split()[1:])) for s in lines if s.startswith('VSIM ')]
assert rows and rows[-1].vgc>rows[0].vgc
assert all(not x.lock and (not x.use or x.known) for x in rows)
assert all(x.ms<y.ms for x,y in zip(rows,rows[1:]))
known=[x for x in rows if x.known]
assert any(x.doubt and x.high for x in known)
assert any(x.wrong and not x.doubt for x in known)
assert all(not x.use and not x.submit for x in known if x.doubt or x.wrong or x.disagree)
on=next(x.ms for x in rows if x.high)
off=next(x.ms for x in rows if not x.high and x.ms>on)
withdraw=next(x.ms for x in known if x.ms>=on and not x.use)
returnAt=next(x.ms for x in known if x.ms>=off and x.use)
assert any(x.use for x in rows if x.ms<on)
def duration(pred):
    return sum(y.ms-x.ms for x,y in zip(rows,rows[1:]) if pred(x))
result=dict(delayed_worker="A withheld, B permitted",frames=len(rows), known=len(known),stock_sign_changes=len(raw),vgc_sign_changes=len(vgc),
  doubt_frames=sum(x.doubt for x in known),doubt_permitted=sum(x.doubt*x.use for x in known),
  bias_over_200ft_frames=sum(x.wrong for x in known),bias_over_200ft_permitted=sum(x.wrong*x.use for x in known),
  permitted=sum(x.use for x in known),withheld_ms=duration(lambda x:x.known and not x.use),
  withdrawal_after_injection_ms=withdraw-on,first_use_after_removal_ms=returnAt-off,
  withheld_without_injection_ms=duration(lambda x:x.known and not x.high and not x.use),
  stock_example=raw[-4],vgc_example=vgc[-4])
(out/'flight.json').write_text(json.dumps(result,indent=2)+'\n')
print(result)
