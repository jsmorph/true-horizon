import rv32.glide.Decision
import rv32.glide.LoopFile
open P4
namespace GlideRV
open GlideRV.Stream
set_option maxRecDepth 11000
set_option maxHeartbeats 4000000

def band (n : Nat) := min 3 ((n-1600000)/8000)
def key (raw s l fav valid : Nat) :=
  let a := raw + 4000*fav
  let tier := if raw < 1600000 then 0 else 1+band a*12+s*4+l
  if valid = 1 then 1+tier*5000000+a else 0

def PriorityRule (x : Regs) (y : W × W) : Prop :=
  let r := (x 10).toNat
  let s := (x 11).toNat
  let l := (x 12).toNat
  let f := (x 13).toNat
  let a := (x 14).toNat
  r ≤ 4800000 → s ≤ 2 → l ≤ 3 → f ≤ 1 → a ≤ 1 →
    y.1.toNat = key r s l f a ∧ y.1.toNat ≤ 244804001

def wordKey (r s l f a : W) :=
  let v := r+4000*f
  let b := 3-(bit v 1608000 + bit v 1616000 + bit v 1624000)
  ((1-bit r 1600000)*(b*12+s*4+l+1)*5000000+v+1)*a

theorem bin (x : W) (h : x.toNat ≤ 1) : x = 0 ∨ x = 1 := by
  simp only [← UInt32.toNat_inj,UInt32.reduceToNat];omega

theorem priority_correct (x : Regs) (z : x 0 = 0) : PriorityRule x (result priority x) := by
  have eq : (result priority x).1 = wordKey (x 10) (x 11) (x 12) (x 13) (x 14) := by
    simp [result,priority,wordKey,evaluate,Op.write,Op.result,z,sext,li,lt,rev,mul,sub,plus]
  simp only [PriorityRule,eq]
  generalize x 10 = r, x 11 = s, x 12 = l, x 13 = f, x 14 = a
  intro hr hs hl hf ha
  let v := r+4000*f
  let b := 3-(bit v 1608000+bit v 1616000+bit v 1624000)
  have vv : v.toNat = r.toNat+4000*f.toNat := by
    simp only [v,UInt32.toNat_add,UInt32.toNat_mul,UInt32.reduceToNat];omega
  have bv : b.toNat = band v.toNat := by
    simp only [b,band,bit,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]
    repeat' first | split | (simp <;> omega)
  have hb : b.toNat ≤ 3 := by rw [bv];exact Nat.min_le_left _ _
  have tier : (b*12+s*4+l+1).toNat = 1+b.toNat*12+s.toNat*4+l.toNat := by
    simp only [UInt32.toNat_add,UInt32.toNat_mul,UInt32.reduceToNat];omega
  have small : (b*12+s*4+l+1).toNat ≤ 48 := by omega
  rcases bin a ha with a0|a1
  · simp [wordKey,a0,key]
  rw [a1]
  change (((1-bit r 1600000)*(b*12+s*4+l+1)*5000000+v+1)*1).toNat = _ ∧
    (((1-bit r 1600000)*(b*12+s*4+l+1)*5000000+v+1)*1).toNat ≤ _
  simp only [key,bit,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat,↓reduceIte,UInt32.mul_one]
  split
  · simp only [UInt32.sub_self,UInt32.zero_mul,UInt32.zero_add,UInt32.toNat_add,
      UInt32.reduceToNat];omega
  · simp only [UInt32.sub_zero,UInt32.one_mul]
    have scaled : ((b*12+s*4+l+1)*5000000).toNat = (b*12+s*4+l+1).toNat*5000000 := by
      rw [UInt32.toNat_mul];simp only [UInt32.reduceToNat]; omega
    rw [tier] at scaled
    simp only [UInt32.toNat_add,scaled,UInt32.reduceToNat,← vv,← bv]
    have sb : (1 + b.toNat * 12 + s.toNat * 4 + l.toNat) * 5000000 + v.toNat ≤ 244804000 := by omega
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt sb (by decide : 244804000 < 2^32))]
    omega

-- All nonzero keys of reachable rows are strictly above every short row,
-- even if the short incumbent is within the 250 ft hysteresis band.
theorem reachable_first (r s l f r' s' l' f' : Nat)
    (short : r < 1600000) (fav : f ≤ 1) (ok : 1600000 ≤ r') :
    key r s l f 1 < key r' s' l' f' 1 := by
  simp only [key,short,Nat.not_lt.mpr ok,↓reduceIte];omega

def best : List W → Nat → Nat × Nat → Nat × Nat
  | [], _, p => p
  | w::ws, n, p => best ws (n+1) (if p.2 < w.toNat then (n+1,w.toNat) else p)

def BestRule (_ : Regs) (xs : List W) (y : W × W) : Prop :=
  xs.length ≤ 65535 → (y.1.toNat,y.2.toNat) = best xs 0 (0,0)

private theorem selectRows (xs : List W) (r : Regs)
    (h : (r 12).toNat + xs.length ≤ 65535) :
    let y := xs.foldl (cycle bestScan) r
    ((y 10).toNat,(y 11).toNat) = best xs (r 12).toNat ((r 10).toNat,(r 11).toNat) := by
  induction xs generalizing r with
  | nil => rfl
  | cons w xs ih =>
    rw [List.length_cons] at h
    let u := cycle bestScan r w
    have e : u 12 = r 12+1 ∧ u 10 = select (bit (r 11) w) (r 12+1) (r 10) ∧
        u 11 = select (bit (r 11) w) w (r 11) := by
      simp [u,cycle,bestScan,mv,lt,choose,bump,input,evaluate,Op.write,Op.result,sext,select]
    have n : (u 12).toNat = (r 12).toNat+1 := by
      rw [e.1,UInt32.toNat_add];simp only [UInt32.reduceToNat];omega
    have recu := ih u (by omega)
    dsimp only at recu ⊢
    rw [List.foldl_cons,recu,n,e.2.1,e.2.2,best]
    simp only [bit,UInt32.lt_iff_toNat_lt]
    split
    · rw [yes,yes,← e.1,n]
    · rw [no,no]

theorem best_correct (r : Regs) (xs : List W) (z : r 0 = 0) :
    let y := compute bestScan r xs
    BestRule r xs (y 10,y 11) := by
  intro y hl
  let u := evaluate bestScan.start r
  have init : u 10 = 0 ∧ u 11 = 0 ∧ u 12 = 0 := by
    simp [u,bestScan,mv,evaluate,Op.write,Op.result,z,sext]
  have ans := selectRows xs u (by simpa [init.2.2] using hl)
  rw [init.1,init.2.1,init.2.2] at ans
  exact ans
end GlideRV
