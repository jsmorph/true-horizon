import rv32.glide.Flight
import rv32.glide.Scaling
namespace GlideRV
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

theorem signed_bounds (n : Int) (h : n.natAbs ≤ 100000000) :
    let w := UInt32.ofInt n
    signedRange w ∧ magnitude w = n.natAbs ∧
      headPart w = ((-n).toNat+9999)/10000 ∧ tailPart w = n.toNat/10000 := by
  simp only [signedRange,headPart,tailPart,magnitude,UInt32.ofInt,UInt32.toNat_ofNat']
  split <;> omega

structure WindInput (a : Air) where
  n : Int
  e : Int
  c : Int
  s : Int
  valid : n.natAbs ≤ 5000 ∧ e.natAbs ≤ 5000 ∧ c.natAbs ≤ 10000 ∧ s.natAbs ≤ 10000
  dot : Pair
  parts : Pair
  projection : On pc_project app_project project
    [.ofInt n,.ofInt e,.ofInt c,.ofInt s] dot
  rounding : On pc_resolve app_resolve resolve [dot.1,dot.2] parts
  packed : a.head.toNat = parts.1.toNat/65536 ∧ a.tail.toNat = parts.1.toNat%65536 ∧
    a.cross = parts.2

def WindComponents {a} (p : WindInput a) :=
  let along := p.n*p.c+p.e*p.s
  let lateral := p.e*p.c-p.n*p.s
  a.head.toNat = ((-along).toNat+9999)/10000 ∧ a.tail.toNat = along.toNat/10000 ∧
    a.cross.toNat = (lateral.natAbs+9999)/10000

theorem components_image {a} (p : WindInput a) : WindComponents p := by
  obtain ⟨x,call,args⟩ := p.projection
  obtain ⟨z,round,vec⟩ := p.rounding
  simp at args vec
  obtain ⟨eq,ok⟩ := post project_file.2.2 call p.n p.e p.c p.s args.1 args.2.1 args.2.2.1 args.2.2.2
  obtain ⟨hn,he,hc,hs⟩ := p.valid
  obtain ⟨_,_,f,g⟩ := ok hn he hc hs
  obtain ⟨i,_,head,tail⟩ := signed_bounds _ f
  obtain ⟨j,v,_⟩ := signed_bounds _ g
  have r := post resolve_file.2.2 round
  simp only [ResolveRule,vec,eq] at r
  obtain ⟨h,t,c,_⟩ := r i j
  exact ⟨p.packed.1.trans (h.trans head),p.packed.2.1.trans (t.trans tail),
    by rw [p.packed.2.2,c,crossPart,v]⟩

def LevelCall (code level : W) :=
  1800000000 ≤ code.toNat ∧ code.toNat ≤ 2400000000 ∧
    ∃ y, On pc_levels app_levels levels [code,0] y ∧ y.1 = level

def MarginAt (code m : W) :=
  1800000000+125*m.toNat ≤ code.toNat ∧ code.toNat < 1800000000+125*(m.toNat+1)

theorem levels_image {code level} (call : LevelCall code level) :
    MarginAt code level ∧ level.toNat ≤ 4800000 ∧
    (level.toNat ≥ 1600000 ↔ code.toNat ≥ 2000000000) := by
  obtain ⟨lo,hi,y,⟨r,h,args⟩,rfl⟩ := call
  simp at args
  have e := post levels_file.2.2 h
  simp only [LevelsRule,args] at e
  obtain ⟨a,b,c,_⟩ := e lo hi (by decide)
  exact ⟨⟨a,b⟩,c,by omega⟩

-- If the adapter selects the nearer endpoint using the exact midpoint
-- test, the chosen integer is within half a tick. Either tie is allowed.
theorem nearest_bound {d n l u w : Nat} (h : Down d l n)
    (up : n ≤ u*d ∧ u*d < n+d) (hd : 0 < d)
    (pick : (w = l ∧ 2*n ≤ l*d+u*d) ∨ (w = u ∧ l*d+u*d ≤ 2*n)) :
    2*n ≤ 2*(w*d)+d ∧ 2*(w*d) ≤ 2*n+d := by
  unfold Down at h
  have z := (adjacent (n := n) (lo := l) (hi := u) (d := d)
    ⟨h.1,by rw [Nat.add_mul,Nat.one_mul];exact h.2,up⟩ hd).2
  have gap := Nat.mul_le_mul_right d z
  rw [Nat.add_mul,Nat.one_mul] at gap
  rcases pick with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
end GlideRV
