import rv32.glide.Termination
namespace GlideRV.Stream
set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

def scan (ray : Bool) : Loop := if ray then rayScan else fieldScan
def answer (r : Regs) := ((r 14).toNat,(r 15).toNat)

def update (ray : Bool) (d height ground need due known : W) (prev loc : W) : W × W :=
  let room := height-ground
  if ray then
    let active := loc*known*(1-bit height 2130272000)*(1-bit room (due+2000000000))
    (select ((1-bit room (need+2000000000))*active) d prev,active)
  else
    let score := (room-due)*known
    (select (bit score prev) score prev,select (bit score prev) d loc)

def updateAt (ray : Bool) (r : Regs) (w : W) :=
  let d := r 5 + r 13
  let need := select (bit d 2000) d 2000*r 12
  update ray d (r 10-d*r 11) (w*20) need (select (bit 600000 need) 600000 need)
    (bit w 20000001) (r 14) (r 15)

theorem cycle_eq (ray : Bool) (r : Regs) (w : W) (z : r 0 = 0) :
    let u := cycle (scan ray) r w
    u 0 = 0 ∧ u 5 = r 5+r 13 ∧ u 10 = r 10 ∧ u 11 = r 11 ∧ u 12 = r 12 ∧
    u 13 = r 13 ∧ (u 14,u 15) = updateAt ray r w := by
  cases ray <;> simp [scan,rayScan,fieldScan,cycle,bump,clearance,fieldUpdate,rayUpdate,cap,
    plus,sub,mul,lt,rev,li,choose,evaluate,Op.write,Op.result,P4.sext,input,
    updateAt,update,select,z]

structure Config where
  a : Nat
  v : Nat
  r : Nat
  stride : Nat

def params (r : Regs) : Config := ⟨(r 10).toNat,(r 11).toNat,(r 12).toNat,(r 13).toNat⟩

def Limits (c : Config) (last : Nat) :=
  c.a ≤ 20000000 ∧ c.v ≤ 50000 ∧ c.r ≤ 5000 ∧ 0 < c.stride ∧
  last ≤ 80000 ∧ last*c.v ≤ 750000000

def StateOK (c : Config) (d : Nat) (r : Regs) :=
  r 0 = 0 ∧ (r 5).toNat = d ∧ (r 10).toNat = 2000000000 + 20*c.a ∧
  (r 11).toNat = 2*c.v ∧ (r 12).toNat = c.r ∧ (r 13).toNat = c.stride

-- The extra code 20000001 denotes a gap. A zero score is reserved for
-- unknown fields. All valid biased margins are strictly positive.
def next (ray : Bool) (c : Config) (d g : Nat) (p : Nat × Nat) :=
  let h := 2000000000 + 20*c.a - 2*(d*c.v)
  let need := min d 2000*c.r
  let due := min need 600000
  let room := h - 20*g
  if ray then
    if p.2 = 1 ∧ g ≤ 20000000 ∧ h ≥ 2130272000 ∧ room ≥ 2000000000+due then
      (if room ≥ 2000000000+need then d else p.1,1)
    else (p.1,0)
  else
    let score := if g ≤ 20000000 then room-due else 0
    if score < p.1 then (score,d) else p

def sweep (ray : Bool) (c : Config) : List W → Nat → Nat × Nat → Nat × Nat
  | [], _, p => p
  | w::xs, d, p => sweep ray c xs (d+c.stride) (next ray c (d+c.stride) w.toNat p)

def seed (ray : Bool) (r : Regs) : Nat × Nat := if ray then (0,1) else ((r 14).toNat,0)

theorem init_eq (ray : Bool) (r : Regs) (z : r 0 = 0) (ha : (r 10).toNat ≤ 20000000)
    (hv : (r 11).toNat ≤ 50000) :
    let u := evaluate (scan ray).start r
    StateOK (params r) 0 u ∧ answer u = seed ray r := by
  cases ray <;> simp [scan,rayScan,fieldScan,init,li,evaluate,Op.write,Op.result,mul,plus,mv,
    P4.sext,StateOK,params,answer,seed,z,UInt32.toNat_add,UInt32.toNat_mul] <;> omega

theorem finish_eq (ray : Bool) (u : Regs) :
    let t := evaluate (scan ray).finish u
    ((t 10).toNat,(t 11).toNat) = answer u := by
  cases ray <;> simp [scan,rayScan,fieldScan,finish,mv,evaluate,Op.write,Op.result,P4.sext,answer]
end GlideRV.Stream
