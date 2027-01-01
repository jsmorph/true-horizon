import rv32.glide.Tiles
import rv32.glide.QuantProof
import rv32.glide.ScanProof
open P4
namespace GlideRV
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def HorizonEndRule (x : Regs) (y : W × W) : Prop :=
  (x 10).toNat ≤ 20000000 → 0 < (x 11).toNat →
  0 < y.1.toNat ∧ ∀ d : Nat, 0 < d → (d < y.1.toNat ↔ d < 80000 ∧ d*(x 11).toNat + 65136000 ≤ 10*(x 10).toNat)

theorem horizonEnd_correct (x : Regs) (z : x 0 = 0) : HorizonEndRule x (result horizonEnd x) := by
  intro ha hv
  have nz : x 11 ≠ 0 := by intro b;rw [b] at hv;contradiction
  let n := ((x 10-6513600)*10/x 11)*(1-bit (x 10) 6513600)+1
  have eq : (result horizonEnd x).1 = select (bit n 80000) n 80000 := by
    simp [result,horizonEnd,Stream.lt,Stream.sub,Stream.mul,div,Stream.cap,Stream.rev,
      n,li,choose,select,evaluate,Op.write,Op.result,sext,z,quotient,nz]
  rw [eq,Stream.lower]
  unfold n
  simp only [bit,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]
  split
  · simp only [UInt32.sub_self,UInt32.mul_zero,UInt32.zero_add,UInt32.reduceToNat]
    refine ⟨by decide,?_⟩
    intro d pos
    have h := Nat.mul_le_mul pos hv
    omega
  · have q := Nat.div_le_self (((x 10).toNat-6513600)*10) (x 11).toNat
    have v : ((x 10-6513600)*10).toNat = ((x 10).toNat-6513600)*10 := by
      simp only [UInt32.toNat_mul,UInt32.toNat_sub,UInt32.reduceToNat];omega
    simp only [UInt32.sub_zero,UInt32.mul_one,UInt32.toNat_add,UInt32.toNat_div,v,UInt32.reduceToNat]
    rw [Nat.mod_eq_of_lt (show (((x 10).toNat-6513600)*10 / (x 11).toNat + 1) < 2^32 by omega)]
    refine ⟨by rw [Nat.lt_min];exact ⟨Nat.succ_pos _,by decide⟩,?_⟩
    intro d pos
    have le := Nat.le_div_iff_mul_le hv (x := d) (y := ((x 10).toNat-6513600)*10)
    omega

def CellRule (x : Regs) (y : W × W) : Prop :=
  let i := (x 10).toNat
  let j := (x 11).toNat
  let u := (x 12).toNat
  let v := (x 13).toNat
  let w := (x 14).toNat
  0 < w → w ≤ 1296000 → i ≤ w/2 → j ≤ w → u ≤ 131071 → v ≤ 131071 →
    y.1.toNat = (if 65536 ≤ i+u ∧ i+u < 65536+w/2 then i+u-65536 else 4294967295) ∧
    y.2.toNat < w ∧ (y.2.toNat+65536)%w = (j+v)%w

theorem cell_correct (x : Regs) (z : x 0 = 0) : CellRule x (result cell x) := by
  let a := x 10 + x 12 - 65536
  let b := x 11 + x 13 + x 14 - 65536%x 14
  have eq (nz : x 14 ≠ 0) : result cell x =
      (select (bit a (x 14/2)) a 4294967295, b%x 14) := by
    simp [result,cell,Stream.lt,Stream.plus,Stream.sub,rem,div,a,b,li,choose,select,evaluate,
      Op.write,Op.result,sext,z,remainder,quotient,nz]
  simp only [CellRule]
  intro hw bound hi hj hu hv
  rw [eq (by intro h;rw [h] at hw;contradiction)]
  have m := Nat.mod_lt 65536 hw
  have bv : b.toNat + 65536%(x 14).toNat = (x 11).toNat+(x 13).toNat+(x 14).toNat := by
    simp only [b,UInt32.toNat_sub,UInt32.toNat_add,UInt32.toNat_mod,UInt32.reduceToNat];omega
  constructor
  · simp only [bit,UInt32.lt_iff_toNat_lt,UInt32.toNat_div,UInt32.reduceToNat]
    split <;> simp only [yes,no,a,UInt32.toNat_sub,UInt32.toNat_add,UInt32.reduceToNat] at * <;>
      split <;> omega
  · rw [UInt32.toNat_mod]
    exact ⟨Nat.mod_lt _ hw,by rw [Nat.mod_add_mod, ← Nat.add_mod_mod, bv, Nat.add_mod_right]⟩

def VertexRule (x : Regs) (y : W × W) : Prop :=
  let w := (x 12).toNat
  let k := (x 13).toNat
  0 < w → w ≤ 1296000 → (x 10).toNat < w/2 → (x 11).toNat < w → k < 4 →
    let i := (x 10).toNat+k/2
    let j := ((x 11).toNat+k%2)%w
    y.1.toNat = i/256*65536+j/256 ∧ y.2.toNat = i%256*256+j%256 ∧ y.2.toNat < 65536

theorem vertex_correct (x : Regs) (z : x 0 = 0) : VertexRule x (result vertex x) := by
  simp only [VertexRule]
  intro hw wh hi hj hk
  have nz : x 12 ≠ 0 := by intro b;rw [b] at hw;contradiction
  let i := x 10+x 13/2
  let j := (x 11+x 13%2)%x 12
  have eq : result vertex x = (i/256*65536+j/256,i%256*256+j%256) := by
    simp [result,vertex,Stream.plus,Stream.mul,rem,div,i,j,li,evaluate,Op.write,Op.result,sext,z,
      remainder,quotient,nz]
    exact UInt32.add_comm _ _
  have iv : i.toNat = (x 10).toNat+(x 13).toNat/2 := by
    simp only [i,UInt32.toNat_add,UInt32.toNat_div,UInt32.reduceToNat];omega
  have jv : j.toNat = ((x 11).toNat+(x 13).toNat%2)%(x 12).toNat := by
    unfold j;rw [UInt32.toNat_mod];congr 1
    simp only [UInt32.toNat_add,UInt32.toNat_mod,UInt32.reduceToNat];omega
  have jb := Nat.mod_lt ((x 11).toNat+(x 13).toNat%2) hw
  rw [eq]
  simp only [UInt32.toNat_add,UInt32.toNat_div,UInt32.toNat_mul,UInt32.toNat_mod,
    UInt32.reduceToNat,iv,jv];omega

def higherW (x y : W) := select (bit x y) y x
def top (x : Regs) := higherW (higherW (higherW (x 10) (x 11)) (x 12)) (x 13)
def summit (x : Regs) :=
  max (max (max (x 10).toNat (x 11).toNat) (x 12).toNat) (x 13).toNat

theorem top_eq (x : Regs) : (top x).toNat = summit x := by
  have h (a b : W) : (higherW a b).toNat = max a.toNat b.toNat := by
    simp only [higherW,bit,UInt32.lt_iff_toNat_lt]
    split <;> simp only [yes,no] <;> omega
  simp only [top,h,summit]

def PeakRule (x : Regs) (y : W × W) : Prop :=
  let u := summit x / 2 * 2
  summit x ≤ 65536 → y.2.toNat = u ∧
    if 12956 ≤ u ∧ u < 65536 then
      y.1.toNat ≤ 20000000 ∧
      (u-12956)*125000 ≤ (y.1.toNat-53600)*381 ∧
      (y.1.toNat-53600)*381 < (u-12956)*125000 + 381 ∧ y.1.toNat ≥ 53600
    else y.1 = 20000001

theorem peak_correct (x : Regs) (z : x 0 = 0) : PeakRule x (result peak x) := by
  let e := top x / 2 * 2
  let m := e-12956
  let q := (m*32+380)/381+m*328+53600
  have eq : result peak x = (select (bit m 52580) q 20000001,e) := by
    simp [result,peak,top,higher,higherW,e,m,q,Stream.lt,Stream.plus,Stream.mul,Stream.sub,
      div,li,choose,select,evaluate,Op.write,Op.result,sext,z,quotient]
  simp only [PeakRule,eq]
  intro h
  have ev : e.toNat = summit x / 2 * 2 := by
    simp only [e,UInt32.toNat_mul,UInt32.toNat_div,top_eq,UInt32.reduceToNat];omega
  have mv : m.toNat = (2^32-12956+e.toNat)%2^32 := by
    unfold m; rw [UInt32.toNat_sub];rfl
  refine ⟨ev,?_⟩
  simp only [bit,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]
  split
  · rw [ite_eq_left (by omega),yes]
    have m1 : m.toNat = e.toNat-12956 := by omega
    have qv : q.toNat = (m.toNat*32+380)/381+m.toNat*328+53600 := by
      simp only [q,UInt32.toNat_add,UInt32.toNat_mul,UInt32.toNat_div,UInt32.reduceToNat]
      have lo : m.toNat ≤ 52579 := by omega
      rw [Nat.mod_eq_of_lt (show m.toNat*32 < 2^32 by omega),Nat.mod_eq_of_lt (show m.toNat*32+380 < 2^32 by omega),
        Nat.mod_eq_of_lt (show m.toNat*328 < 2^32 by omega)]
      omega
    rw [qv,m1,ev];omega
  · rw [ite_eq_right (by omega),no]
end GlideRV
