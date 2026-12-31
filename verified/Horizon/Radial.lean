module
public import Std
@[expose] public section
namespace Horizon

-- Fixed-cost binary square root. At every comparison the candidate
-- is strictly below 2^32, even on the largest UInt64 input.
def rootBit (n r k : UInt64) : UInt64 :=
  let mid := r+k
  if mid*mid ≤ n then mid else r

def RootWindow (n r : UInt64) (w : Nat) : Prop :=
  r.toNat*r.toNat ≤ n.toNat ∧ n.toNat < (r.toNat+w)*(r.toNat+w) ∧
  r.toNat+w ≤ 4294967296

theorem bit_window (n r k : UInt64) (h : RootWindow n r (2*k.toNat)) (hk : 0 < k.toNat) :
    RootWindow n (rootBit n r k) k.toNat := by
  obtain ⟨lo,hi,bd⟩ := h
  have mid : (r+k).toNat = r.toNat+k.toNat := by rw [UInt64.toNat_add]; omega
  have bound : (r+k).toNat ≤ 4294967295 := by omega
  have sq : ((r+k)*(r+k)).toNat = (r.toNat+k.toNat)*(r.toNat+k.toNat) := by
    rw [UInt64.toNat_mul,Nat.mod_eq_of_lt,mid]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul bound bound) (by decide)
  simp only [RootWindow,rootBit,UInt64.le_iff_toNat_le,sq]
  split
  · rename_i h
    rw [mid,show r.toNat+k.toNat+k.toNat = r.toNat+2*k.toNat by omega]
    exact ⟨h,hi,bd⟩
  · exact ⟨lo,by omega,by omega⟩

def rootFour (n r k : UInt64) : UInt64 :=
  let a := rootBit n r (8*k)
  let b := rootBit n a (4*k)
  let c := rootBit n b (2*k)
  rootBit n c k

theorem four_window (n r k : UInt64) (h : RootWindow n r (16*k.toNat)) (hk : 0 < k.toNat) :
    RootWindow n (rootFour n r k) k.toNat := by
  have limit := h.2.2
  have a : (8*k).toNat = 8*k.toNat := by simp [UInt64.toNat_mul]; omega
  have b : (4*k).toNat = 4*k.toNat := by simp [UInt64.toNat_mul]; omega
  have c : (2*k).toNat = 2*k.toNat := by simp [UInt64.toNat_mul]; omega
  have s := bit_window n r (8*k) (by rw [show 2*(8*k).toNat = 16*k.toNat by omega]; exact h) (by omega)
  have t := bit_window n _ (4*k) (by rw [show 2*(4*k).toNat = (8*k).toNat by omega]; exact s) (by omega)
  have u := bit_window n _ (2*k) (by rw [show 2*(2*k).toNat = (4*k).toNat by omega]; exact t) (by omega)
  rw [c] at u
  exact bit_window _ _ _ u hk

def root32 (n : UInt64) : UInt64 :=
  let a := rootFour n 0 268435456
  let b := rootFour n a 16777216
  let c := rootFour n b 1048576
  let d := rootFour n c 65536
  let e := rootFour n d 4096
  let f := rootFour n e 256
  let g := rootFour n f 16
  rootFour n g 1

theorem root_spec (n : UInt64) : RootWindow n (root32 n) 1 := by
  have h : RootWindow n 0 4294967296 := by
    exact ⟨Nat.zero_le _,n.toNat_lt,by decide⟩
  have a := four_window n _ 268435456 h (by decide)
  have b := four_window n _ 16777216 a (by decide)
  have c := four_window n _ 1048576 b (by decide)
  have d := four_window n _ 65536 c (by decide)
  have e := four_window n _ 4096 d (by decide)
  have f := four_window n _ 256 e (by decide)
  have g := four_window n _ 16 f (by decide)
  exact four_window n _ 1 g (by decide)

def planarRange (x y : UInt64) : UInt64 :=
  root32 (x*x+y*y)

def IsRange (x y d : Nat) : Prop :=
  d*d ≤ x*x+y*y ∧ x*x+y*y < (d+1)*(d+1)

theorem planar_spec (x y : UInt64) (hx : x.toNat ≤ 2000000000) (hy : y.toNat ≤ 2000000000) :
    IsRange x.toNat y.toNat (planarRange x y).toNat := by
  have hi := Nat.mul_le_mul hx hx
  have hj := Nat.mul_le_mul hy hy
  have eq : (x*x+y*y).toNat = x.toNat*x.toNat+y.toNat*y.toNat := by
    simp only [UInt64.toNat_add,UInt64.toNat_mul]; omega
  have h : RootWindow (x*x+y*y) (planarRange x y) 1 := root_spec _
  unfold RootWindow at h
  rw [eq] at h
  exact ⟨h.1,h.2.1⟩

-- Complete the crosswind triangle without asking the host for a root.
def windForward (tas cross : UInt64) : UInt64 :=
  if cross < tas then root32 (tas*tas-cross*cross) else 0

def ForwardLimit (v c f : Nat) : Prop :=
  (v ≤ c → f = 0) ∧
  (c < v → f*f+c*c ≤ v*v ∧ v*v < (f+1)*(f+1)+c*c)

theorem forward_spec (v c : UInt64) (hv : v.toNat ≤ 2000000000) :
    ForwardLimit v.toNat c.toNat (windForward v c).toNat := by
  simp only [ForwardLimit,windForward,UInt64.lt_iff_toNat_lt]
  split
  · rename_i h
    have lo := Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h)
    have hi := Nat.mul_le_mul hv hv
    have le : c*c ≤ v*v := by simp only [UInt64.le_iff_toNat_le,UInt64.toNat_mul]; omega
    have eq : (v*v-c*c).toNat = v.toNat*v.toNat-c.toNat*c.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ le,UInt64.toNat_mul,UInt64.toNat_mul]; omega
    have spec := root_spec (v*v-c*c)
    unfold RootWindow at spec
    rw [eq] at spec
    omega
  · rename_i h; simp [h]

end Horizon
