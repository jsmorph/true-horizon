"""Generate straight-line word circuits. Neither this scheduler nor its CSE is trusted.
The Lean proof compares native row execution with the independently specified policy."""
from pathlib import Path
import json

ROOT = Path("build/rv32/vsim/proof")
class Wire:
    def __init__(self, slot, text):
        self.slot, self.text = slot, text
    def __add__(self, other): return op("add", self, other, "({} + {})")
    def __sub__(self, other): return op("sub", self, other, "({} - {})")
    def __mul__(self, other): return op("mul", self, other, "({} * {})")
    def __and__(self, other): return op("band", self, other, "(both {} {})")
    def __or__(self, other): return op("bor", self, other, "(either {} {})")
    def __invert__(self): return cast(lit(1)-self, f"(inv {self.text})")
    def lt(self, other): return op("lt", self, other, "(bit {} {})")
    def eq(self, other):
        rhs = wire(other)
        return cast(op("xor", self, rhs, "({} ^^^ {})").lt(1), f"(eqw {self.text} {rhs.text})")
    def choose(self, x, y):
        x,y = wire(x),wire(y)
        return cast(y+(x-y)*self,f"(pick {self.text} {x.text} {y.text})")

def cast(w, text): return Wire(w.slot, text)
def at(i): return Wire(i, f"(x {i})")
def wire(y): return y if isinstance(y,Wire) else lit(y)
def emit(k,a,b):
    key=(k,a,b)
    if key not in seen:
        seen[key] = start+len(rows)
        rows.append((k,seen[key],a,b))
    return seen[key]
def lit(n):
    if 0 <= n < 2048: return Wire(emit(f"lit {n}",0,0),str(n))
    if n>=2048: return cast(lit(n//1024)*1024 + n%1024,str(n))
    raise ValueError(n)
def op(k,x,y,fmt):
    y=wire(y)
    return Wire(emit(k,x.slot,y.slot),fmt.format(x.text,y.text))
def let(name, expr):
    w=wire(expr)
    names.append((name,w.text))
    return cast(w,name)
class T:
    def __init__(self,lo,hi=None):
        self.lo,self.hi=(at(lo),at(lo+1)) if hi is None else (lo,hi)
    def words(self): return [self.lo,self.hi]
    def plus(self,k):
        l=self.lo+k
        return T(l,self.hi+l.lt(self.lo))
    def lt(self,y): return self.hi.lt(y.hi)|(self.hi.eq(y.hi)&self.lo.lt(y.lo))
    def bind(self,s):
        return T(let(s+'L',self.lo),let(s+'H',self.hi))
    def choose(self,b,y): return T(b.choose(self.lo,y.lo),b.choose(self.hi,y.hi))

def begin(first):
    global start,rows,seen,names
    start,rows,seen,names=first,[],{},[]
def reuse_slots(ops, first):
    # Inputs are permanent. Recycle a temporary after both reads in its
    # last consuming row. The native proof checks the rewritten schedule.
    last = {v:i for i,(_,_,a,b) in enumerate(ops) for v in (a,b)}
    loc = {i:i for i in range(first)}
    free, result, space = [], [], first
    for i,(k,d,a,b) in enumerate(ops):
        x,y = loc[a],loc[b]
        for v in sorted({a,b}):
            if v >= first and last[v] == i:
                free.append(loc.pop(v))
        if d >= first:
            if free:
                loc[d] = free.pop()
            else:
                loc[d] = space
                space += 1
        result.append((k,loc[d],x,y))
    return result,space

def build(name,values,*,reuse=False):
    # Stage all outputs before overwriting any input, even when an output is a direct copy.
    values=[wire(v) for v in values]
    z=lit(0)
    temp=[emit('copy',v.slot,z.slot) if v.slot<start else v.slot for v in values]
    space=start+len(rows)
    for i,s in enumerate(temp): rows.append(('copy',i,s,z.slot))
    if reuse:
        rows[:],space = reuse_slots(rows,start)
    assert space<=512
    body=',\n    '.join(f'⟨.{k},{d},{a},{b}⟩' for k,d,a,b in rows)
    var=''.join(f'  let {k} : W := {v}\n' for k,v in names)
    args=',\n   '.join(v.text for v in values)
    syms=', '.join(f'x {i}' for i in range(len(values)))
    rewrite='\n  '.join(f'rw [h {i} (by decide)]' for i in range(len(values)))
    source=f"""import vsim.proof.Logic
open P4 GlideRV
namespace VSIM.{name}
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option Elab.async false
def rows : List Row :=
  [{body}]
def size : Nat := {space}
def output (x : Words) : List W := [{syms}]
def low (x : Words) : List W :=
{var}  [{args}]

theorem symbolic (x y : Words) (h : agree size y (rows.foldl Row.update x)) :
    output y = low x := by
  unfold output
  {rewrite}
  simp (config := {{decide := true, maxSteps := 4000000}}) only [rows,List.foldl_cons,List.foldl_nil,Row.update,put, ↓reduceIte, Bin.eval]
  try rfl
end VSIM.{name}
"""
    (ROOT/f"{name}Rows.lean").write_text(source)
    print(name,space,'words',len(rows),'assignments')
    return {'size':space,'rows':len(rows),'outputs':len(values)}
