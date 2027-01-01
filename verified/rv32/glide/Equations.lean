import rv32.glide.Programs
open P4
namespace GlideRV

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
def result (ops : body) (r : Regs) := (evaluate ops r 10, evaluate ops r 11)
def select (b x y : W) := y + (x-y)*b

theorem project_eq (r : Regs) :
    result project r = (r 10*r 12 + r 11*r 13, r 11*r 12 - r 10*r 13) := by
  simp [result,project,evaluate,Op.write,Op.result]

theorem limit_eq (r : Regs) :
    result limit r = (select (bit (r 12) (r 10)) (r 12) (r 10),
      select (bit (r 12) (r 10)) (r 13) (r 11)) := by
  simp [result,limit,choose,select,evaluate,Op.write,Op.result]

theorem smooth_eq (r : Regs) (z : r 0 = 0) :
    let mean := (r 10 + r 11 + r 11 + r 12)/4
    (result smooth r).1 = select (bit mean (r 11)) mean (r 11) := by
  simp [result,smooth,li,choose,select,evaluate,Op.write,Op.result,z,sext,quotient]

theorem start_eq (r : Regs) (z : r 0 = 0) :
    (result start r).1 = r 10 - (r 11 + r 12)*100 := by
  simp [result,start,li,evaluate,Op.write,Op.result,z,sext]

def gate (v c f h t : W) :=
  bit c v * (1 - bit (v*v) (f*f+c*c)) * bit (v*v) ((f+1)*(f+1)+c*c) *
  bit h (f+t) * bit v (50*(f+t-h))

def windWords (v c f h t r : W) :=
  let ok := gate v c f h t
  let g := (f+t-h)*ok
  let den := r*g
  (quotient (607612*v+den-1) den * ok, g)

theorem wind_eq (x : Regs) (z : x 0 = 0) :
    result wind x = windWords (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) := by
  simp [result,wind,windWords,gate,li,evaluate,Op.write,Op.result,z,sext]

def costWords (v w t r : W) :=
  let p := 3569*t*v
  let a := p/10000*v
  let b := (p%10000*v+10000+4294967295)/10000
  (quotient (a+b+r+4294967295) r, ((v*v-w*w)*44271+1000000+4294967295)/1000000)

theorem costs_eq (x : Regs) :
    result costs x = costWords (x 10) (x 11) (x 12) (x 13) := by
  simp [result,costs,costWords,li,evaluate,Op.write,Op.result,sext,quotient,remainder]

def classification (a used lost need due known : W) :=
  select known ((1-bit a (130272000+lost)) * (1-bit a (used+due)) * (2-bit a (used+need))) 3

def pointWords (a v d g reserve field known : W) :=
  let need := select (bit d 2000) d 2000 * reserve
  let due := select (bit 600000 need * (1-field)) 600000 need
  let lost := d*v + d*v
  let used := g*20 + lost
  (2000000000 + a*20 - (used+due), classification (a*20) used lost need due known)

theorem point_eq (x : Regs) (z : x 0 = 0) :
    result point x = pointWords (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) := by
  simp [result,point,pointWords,classification,li,choose,select,evaluate,Op.write,Op.result,z,sext]

def stepWords (tag d prev : W) :=
  (select ((bit tag 3 - bit tag 2)*bit prev d) d prev, bit 0 tag * bit tag 3)

theorem advance_eq (x : Regs) (z : x 0 = 0) :
    result advance x = stepWords (x 10) (x 11) (x 12) := by
  simp [result,advance,stepWords,li,choose,select,evaluate,Op.write,Op.result,z,sext]

theorem eligible_eq (x : Regs) (z : x 0 = 0) :
    (result eligible x).1 = select ((1-bit (x 11) 2000000000) *
      (1-bit (x 11) (x 12+1000000)) * (x 13 * bit (x 12) 2200000001)) (x 10) 65535 := by
  simp [result,eligible,li,choose,select,evaluate,Op.write,Op.result,z,sext]
end GlideRV
