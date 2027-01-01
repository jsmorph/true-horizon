import rv32.glide.FlightSpec
import rv32.glide.Binary
import rv32.glide.Physical

namespace GlideRV.Bridge.Aircraft
open GlideRV.Binary
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000

-- All admission tests are on the original binary32 numbers, their
-- mathematical scaled integers or a bit supplied by the caller.
structure Domain (i : Regs) : Prop where
  finite : ∀ j, j < 6 → exponent (mag (i j)) ≤ 143
  north : (signed (i 0) 10).natAbs ≤ 5000
  east : (signed (i 1) 10).natAbs ≤ 5000
  cos : (signed (i 2) 10000).natAbs ≤ 10000
  sin : (signed (i 3) 10000).natAbs ≤ 10000
  tas : pos (i 4) ∧ nearestNat (i 4) 10 ≤ 3000
  ratio : pos (i 5) ∧ 400 ≤ nearestNat (i 5) 100 ∧ nearestNat (i 5) 100 ≤ 6000
  speed : Scalable (i 4) 1 0 ∧ up (i 4) 1 0 ≤ 300
  turn : Scalable (i 8) 1 0 ∧ up (i 8) 1 0 ≤ 180
  height : Scalable (i 6) 100 6553600 ∧ down (i 6) 100 6553600 ≤ 20000000
  reserve : Scalable (i 7) 1 0 ∧ up (i 7) 1 0 ≤ 5000
  initial : Scalable (i 9) 1 0 ∧ down (i 9) 1 0 ≤ up (i 4) 1 0
  full : i 10 = 0 ∨ i 10 = 1

private theorem scaled {x k y} (h : On pc_nearest app_nearest nearest [x,k] y)
    (hk : 0 < k.toNat ∧ k.toNat ≤ 10000) (he : exponent (mag x) ≤ 143) :
    y.1 = UInt32.ofInt (signed x k) := by
  obtain ⟨r,z,args⟩ := h
  simp at args
  obtain ⟨rfl,rfl⟩ := args
  exact near (post nearest_file.2.2 z) hk he

private theorem unsigned {x k y} (h : On pc_nearest app_nearest nearest [x,k] y)
    (hk : 0 < k.toNat ∧ k.toNat ≤ 10000) (he : exponent (mag x) ≤ 143)
    (p : pos x) (limit : nearestNat x k ≤ 6000) : y.1.toNat = nearestNat x k := by
  rw [scaled h hk he,signed,ite_eq_left p]
  simp [UInt32.ofInt,UInt32.toNat_ofNat',Int.toNat_emod]
  omega

private theorem ends {x k b y} (h : On pc_quant app_quant quant [x,k,b] y)
    (hk : 0 < k.toNat ∧ k.toNat ≤ 10000) (ok : Scalable x k b) :
    y.1.toNat = down x k b ∧ y.2.toNat = up x k b := by
  obtain ⟨r,z,args⟩ := h
  simp at args
  obtain ⟨rfl,rfl,rfl⟩ := args
  exact Binary.endpoints z hk ok

variable {i : Regs}

def Record.entrySpeed (r : Record i) := (r.speed.2-r.slower.1)*i 10+r.slower.1

structure Scaled (i : Regs) (r : Record i) : Prop where
  n : r.north.1 = .ofInt (signed (i 0) 10)
  e : r.east.1 = .ofInt (signed (i 1) 10)
  c : r.cos.1 = .ofInt (signed (i 2) 10000)
  s : r.sin.1 = .ofInt (signed (i 3) 10000)
  tas : r.tas.1.toNat = nearestNat (i 4) 10
  ratio : r.ratio.1.toNat = nearestNat (i 5) 100
  speed : r.speed.2.toNat = up (i 4) 1 0
  initial : r.entrySpeed.toNat = if i 10 = 1 then up (i 4) 1 0 else down (i 9) 1 0
  turn : r.turn.2.toNat = up (i 8) 1 0
  altitude : r.altitude.1.toNat = down (i 6) 100 6553600
  reserve : r.reserve.2.toNat = up (i 7) 1 0

theorem conversions (r : Record i) (d : Domain i) : Scaled i r := by
  have s := (ends r.speedCall (by decide) d.speed.1).2
  have q := (ends r.slowerCall (by decide) d.initial.1).1
  refine ⟨scaled r.nCall (by decide) (d.finite 0 (by decide)),
    scaled r.eCall (by decide) (d.finite 1 (by decide)),
    scaled r.cCall (by decide) (d.finite 2 (by decide)),
    scaled r.sCall (by decide) (d.finite 3 (by decide)),
    unsigned r.tasCall (by decide) (d.finite 4 (by decide)) d.tas.1 (Nat.le_trans d.tas.2 (by decide)),
    unsigned r.ratioCall (by decide) (d.finite 5 (by decide)) d.ratio.1 d.ratio.2.2,s,?_,
    (ends r.turnCall (by decide) d.turn.1).2,(ends r.altCall (by decide) d.height.1).1,
    (ends r.reserveCall (by decide) d.reserve.1).2⟩
  rcases d.full with h|h <;> simp [Record.entrySpeed,h,s,q,UInt32.sub_add_cancel]

def Record.head (r : Record i) := r.parts.1 >>> 16
def Record.tail (r : Record i) := (r.parts.1 <<< 16) >>> 16

theorem unpacked (r : Record i) :
    r.head.toNat = r.parts.1.toNat/65536 ∧ r.tail.toNat = r.parts.1.toNat%65536 := by
  simp only [Record.head,Record.tail,UInt32.toNat_shiftRight,UInt32.toNat_shiftLeft,
    UInt32.reduceToNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.reduceMod,Nat.reducePow]
  exact ⟨trivial,by omega⟩

theorem components (r : Record i) (d : Domain i) :
    r.head.toNat ≤ 10000 ∧ r.tail.toNat ≤ 10000 ∧ r.parts.2.toNat ≤ 10000 := by
  obtain ⟨x,call,args⟩ := r.dotCall
  obtain ⟨z,round,vec⟩ := r.partsCall
  have a := conversions r d
  simp [a.n,a.e,a.c,a.s] at args
  simp at vec
  obtain ⟨eq,ok⟩ := post project_file.2.2 call _ _ _ _ args.1 args.2.1 args.2.2.1 args.2.2.2
  obtain ⟨_,_,f,g⟩ := ok d.north d.east d.cos d.sin
  have result := post resolve_file.2.2 round
  simp only [ResolveRule,vec,eq] at result
  rw [(unpacked r).1,(unpacked r).2]
  exact (result (signed_bounds _ f).1 (signed_bounds _ g).1).2.2.2

def RootRule (v c f : Nat) :=
  f ≤ 4095 ∧ f*f ≤ v*v-c*c ∧ v*v-c*c < (f+1)*(f+1)

theorem proposal (r : Record i) (d : Domain i) :
    RootRule r.tas.1.toNat r.parts.2.toNat r.root.1.toNat := by
  obtain ⟨x,h,args⟩ := r.rootCall
  simp at args
  have rule := post forward_file.2.2 h
  simp only [ForwardRule,args] at rule
  exact rule (by rw [(conversions r d).tas];exact d.tas.2) (components r d).2.2

def Record.air (r : Record i) (d : Domain i) : Air := by
  have a := conversions r d
  have b := components r d
  refine ⟨r.speed.2,r.entrySpeed,r.turn.2,r.ratio.1,r.altitude.1,r.tas.1,r.parts.2,r.root.1,
    r.head,r.tail,r.reserve.2,?_⟩
  rw [a.speed,a.initial,a.turn,a.ratio,a.altitude,a.tas,a.reserve]
  exact ⟨d.speed.2,by split;exact Nat.le_refl _;exact d.initial.2,d.turn.2,d.ratio.2.1,
    d.ratio.2.2,d.height.2,d.tas.2,b.2.2,Nat.le_trans (proposal r d).1 (by decide),
    b.1,b.2.1,d.reserve.2⟩

def Record.vector (r : Record i) (d : Domain i) : WindInput (r.air d) := by
  have a := conversions r d
  refine ⟨signed (i 0) 10,signed (i 1) 10,signed (i 2) 10000,signed (i 3) 10000,
    ⟨d.north,d.east,d.cos,d.sin⟩,r.dot,r.parts,?_,r.partsCall,(unpacked r).1,(unpacked r).2,rfl⟩
  rw [←a.n,←a.e,←a.c,←a.s]
  exact r.dotCall

end GlideRV.Bridge.Aircraft
