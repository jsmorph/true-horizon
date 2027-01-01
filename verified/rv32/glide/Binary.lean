import rv32.glide.Nearest
import rv32.glide.Accuracy
namespace GlideRV.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

def mag (x : W) := x.toNat % 2147483648
abbrev pos (x : W) := x.toNat < 2147483648
def num (x k : W) := significand (mag x)*k.toNat
def den (x : W) := denominator (mag x)
def nearestNat (x k : W) := (num x k*2+den x)/(den x*2)
def signed (x k : W) : Int := if pos x then nearestNat x k else -(nearestNat x k : Int)
def rebased (x k b : W) :=
  if pos x then b.toNat*den x+num x k else b.toNat*den x-num x k
def down (x k b : W) := rebased x k b/den x
def up (x k b : W) := (rebased x k b+den x-1)/den x

def Scalable (x k b : W) : Prop :=
  exponent (mag x) ≤ 144 ∧
  (if pos x then b.toNat*den x+num x k ≤ 4294967295*den x else num x k ≤ b.toNat*den x)

theorem near {r y} (h : NearestRule r y) (k : 0 < (r 11).toNat ∧ (r 11).toNat ≤ 10000)
    (he : exponent (mag (r 10)) ≤ 143) :
    y.1 = UInt32.ofInt (signed (r 10) (r 11)) := by
  obtain ⟨m,_,lo,hi,eq⟩ := h k.1 k.2 he
  have value : nearestNat (r 10) (r 11) = m := by
    apply Nat.div_eq_of_lt_le
    · rw [← Nat.mul_assoc];exact lo
    · rw [Nat.add_mul,Nat.one_mul,← Nat.mul_assoc]
      unfold den num mag
      omega
  rw [signed,value,eq]
  unfold pos
  have cast : UInt32.ofInt (m : Int) = UInt32.ofNat m := by
    simp [UInt32.ofInt,←UInt32.toNat_inj,UInt32.toNat_ofNat',Int.toNat_emod]
  split
  · rw [cast]
  · rw [UInt32.ofInt_neg];rw [cast]

theorem endpoints {r y} (h : Called pc_quant app_quant quant r y)
    (k : 0 < (r 11).toNat ∧ (r 11).toNat ≤ 10000)
    (admitted : Scalable (r 10) (r 11) (r 12)) :
    y.1.toNat = down (r 10) (r 11) (r 12) ∧ y.2.toNat = up (r 10) (r 11) (r 12) := by
  obtain ⟨⟨lo,hi⟩,u,strong,_⟩ := quant_image h k.1 k.2 admitted.1 admitted.2
  let n := rebased (r 10) (r 11) (r 12)
  let d := den (r 10)
  change y.1.toNat*d ≤ n at lo
  change n < y.1.toNat*d+d at hi
  change y.2.toNat*d < n+d at strong
  have low : n ≤ y.2.toNat*d := u.1
  have hd : 0 < d := Nat.pow_pos (by decide)
  constructor
  · exact (Nat.div_eq_of_lt_le lo (by rw [Nat.add_mul,Nat.one_mul];exact hi)).symm
  · change y.2.toNat = (n+d-1)/d
    symm
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul,Nat.one_mul];omega
end GlideRV.Binary
