import rv32.glide.FP32Round
open P4
namespace GlideRV.Bridge.Glue.Flow.FP32
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def key (x : W) : Nat := x.toNat % 2^31
def negative (x : W) : Bool := decide (0x80000000 ≤ x)
def finite (x : W) : Prop := key x < capacity
def inf (x : W) : Bool := key x == capacity
def nan (x : W) : Bool := decide (capacity < key x)
def zero (x : W) : Bool := key x == 0

def encode (k : Nat) (neg : Bool) : W := UInt32.ofNat (k + if neg then 2^31 else 0)

theorem encoded {k : Nat} (bound : k ≤ capacity) (neg : Bool) :
    key (encode k neg) = k ∧ negative (encode k neg) = neg := by
  unfold encode key negative
  unfold capacity at bound
  cases neg <;> simp only [Bool.false_eq_true,↓reduceIte,UInt32.toNat_ofNat',
    UInt32.le_iff_toNat_le,UInt32.reduceToNat,decide_eq_false_iff_not,decide_eq_true_eq] <;> omega

def unit : Nat := 2^149
def qnan : W := 0x7fc00000
def infinite (neg : Bool) := encode capacity neg

-- Round the magnitude of n/d in units of the least subnormal.
def round (n d : Nat) (neg : Bool) := encode (nearest n d) neg

theorem rounded (n d : Nat) (neg : Bool) (positive : 0 < d) :
    Rounded n d (key (round n d neg)) ∧ negative (round n d neg) = neg := by
  have near := optimal n d positive
  have eq := encoded near.1 neg
  exact ⟨by rw [round,eq.1];exact near,eq.2⟩

def fromNat (n : Nat) := round (n*unit) 1 false

def fromInt (n : Int) := round (n.natAbs*unit) 1 (decide (n < 0))

def product (a b : W) : W :=
  let sign := negative a != negative b
  if nan a || nan b || (inf a && zero b) || (zero a && inf b) then qnan
  else if inf a || inf b then infinite sign
  else round (units (key a)*units (key b)) unit sign

def quotient (a b : W) : W :=
  let sign := negative a != negative b
  if nan a || nan b || (inf a && inf b) || (zero a && zero b) then qnan
  else if inf a || zero b then infinite sign
  else if inf b then encode 0 sign
  else round (units (key a)*unit) (units (key b)) sign

theorem ordinary (x : W) (ok : finite x) :
    nan x = false ∧ inf x = false := by
  have a : ¬capacity < key x := by unfold finite at ok;omega
  have b : key x ≠ capacity := by unfold finite at ok;omega
  simp [nan,inf,a,b]

theorem integer (n : Nat) :
    Rounded (n*unit) 1 (key (fromNat n)) ∧ negative (fromNat n) = false :=
  rounded _ _ _ (by decide)

theorem signed (n : Int) :
    Rounded (n.natAbs*unit) 1 (key (fromInt n)) ∧ negative (fromInt n) = decide (n < 0) :=
  rounded _ _ _ (by decide)

theorem mul_correct (a b : W) (ha : finite a) (hb : finite b) :
    Rounded (units (key a)*units (key b)) unit (key (product a b)) ∧
      negative (product a b) = (negative a != negative b) := by
  obtain ⟨na,ia⟩ := ordinary a ha
  obtain ⟨nb,ib⟩ := ordinary b hb
  simp only [product,na,ia,nb,ib,Bool.false_or,Bool.false_and,Bool.and_false,Bool.false_eq_true,↓reduceIte]
  exact rounded _ _ _ (by decide)

theorem div_correct (a b : W) (ha : finite a) (hb : finite b) (nz : zero b = false) :
    Rounded (units (key a)*unit) (units (key b)) (key (quotient a b)) ∧
      negative (quotient a b) = (negative a != negative b) := by
  obtain ⟨na,ia⟩ := ordinary a ha
  obtain ⟨nb,ib⟩ := ordinary b hb
  have pos : 0 < key b := by
    simpa [zero,beq_iff_eq,Nat.pos_iff_ne_zero] using nz
  have d := units_lt pos
  change _ < units (key b) at d
  simp only [quotient,na,ia,nb,ib,nz,Bool.false_or,Bool.and_false,Bool.false_eq_true,↓reduceIte]
  exact rounded _ _ _ (by exact d)

end GlideRV.Bridge.Glue.Flow.FP32
