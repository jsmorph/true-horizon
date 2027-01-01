import rv32.glide.Flight
namespace GlideRV
open GlideRV.Stream
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

-- Coordinates are expressed as nonnegative rational offsets after
-- adding 65536. A location uncertainty interval may only be collapsed
-- if it fits entirely in the same cell.
theorem same_cell {k a n left right : Nat} (leftBound : left ≤ n) (rightBound : n ≤ right)
    (lo : a*k ≤ left) (hi : right < a*k+k) (p : Nat) (l : left ≤ p) (r : p ≤ right) :
    Down k a n ∧ Down k a p ∧ (∀ b, Down k b p → b = a) := by
  refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,?_⟩
  intro b h
  unfold Down at h
  rcases Nat.lt_trichotomy b a with lt|eq|gt
  · have z := Nat.mul_le_mul_right k (show b+1 ≤ a from lt)
    rw [Nat.add_mul,Nat.one_mul] at z
    omega
  · exact eq
  · have z := Nat.mul_le_mul_right k (show a+1 ≤ b from gt)
    rw [Nat.add_mul,Nat.one_mul] at z
    omega

theorem corner_image {x y z k} (cellCall : Called pc_cell app_cell cell x y)
    (width : 0 < (x 14).toNat) (limit : (x 14).toNat ≤ 1296000)
    (hi : (x 10).toNat ≤ (x 14).toNat/2) (hj : (x 11).toNat ≤ (x 14).toNat)
    (hu : (x 12).toNat ≤ 131071) (hv : (x 13).toNat ≤ 131071)
    (valid : y.1.toNat ≠ 4294967295)
    (corner : On pc_vertex app_vertex vertex [y.1,y.2,x 14,k] z) (hk : k.toNat < 4) :
    let w := (x 14).toNat
    let row := (x 10).toNat+(x 12).toNat-65536+k.toNat/2
    let col := (y.2.toNat+k.toNat%2)%w
    (y.2.toNat+65536)%w = ((x 11).toNat+(x 13).toNat)%w ∧
    row ≤ w/2 ∧ col < w ∧ z.1.toNat = row/256*65536+col/256 ∧
    z.2.toNat = row%256*256+col%256 ∧ z.2.toNat < 65536 := by
  obtain ⟨i,j,wrap⟩ := post cell_file.2.2 cellCall width limit hi hj hu hv
  split at i
  · obtain ⟨r,h,args⟩ := corner
    simp at args
    have e := post vertex_file.2.2 h
    simp only [VertexRule,args,i] at e
    exact ⟨wrap,by omega,Nat.mod_lt _ width,e width limit (by omega) j hk⟩
  · contradiction

def codes (r : Regs) := [(r 10).toNat,(r 11).toNat,(r 12).toNat,(r 13).toNat]
theorem peak_image {r y} (call : Called pc_peak app_peak peak r y)
    (valid : ∀ x ∈ codes r, x ≤ 65536) :
    (y.1 = 20000001 ↔ 65536 ∈ codes r ∨ (∀ x ∈ codes r, x < 12956)) ∧
    (y.1 ≠ 20000001 → ∀ x ∈ codes r,
      (x/2*2-12956)*125000 ≤ (y.1.toNat-53600)*381) := by
  simp only [codes,List.forall_mem_cons] at valid ⊢
  simp
  have e := (post peak_file.2.2 call (by unfold summit;omega)).2
  by_cases safe : 12956 ≤ summit r/2*2 ∧ summit r/2*2 < 65536
  · rw [ite_eq_left safe] at e
    unfold summit at e safe
    have n : y.1 ≠ 20000001 := by
      intro f;have u := e.1;rw [f] at u;contradiction
    exact ⟨by simp [n];omega, by intro;omega⟩
  · rw [ite_eq_right safe] at e
    unfold summit at safe
    exact ⟨by simp [e];omega,fun h => False.elim (h e)⟩

def Clear (c : Config) : List W → Nat → Prop
  | [],_ => True
  | w::ws,d =>
    let t := d+c.stride
    w.toNat ≤ 20000000 ∧ 20*w.toNat+2*(t*c.v)+min (ask c t) 600000 ≤ 20*c.a ∧ Clear c ws t

theorem all_clear (c : Config) (xs : List W) (d : Nat) :
    (∀ row ∈ scores c xs d, 2000000000 ≤ row.1) ↔ Clear c xs d := by
  induction xs generalizing d with
  | nil => simp [scores,Clear]
  | cons w ws ih =>
    simp only [scores,List.forall_mem_cons,ih,Clear,score,spaceAt,heightAt]
    rw [← and_assoc, and_congr_left_iff]
    intro _;split <;> omega

theorem minimum_iff {rows : List Row} {out : Row} (low : Lowest rows out) (b : Nat) :
    b ≤ out.1 ↔ ∀ q ∈ rows, b ≤ q.1 := by
  exact ⟨fun h q m => Nat.le_trans h (low.1 q m),fun h => h out (List.mem_of_find?_eq_some low.2)⟩

theorem clearance_image {r xs y e} (p : Planned r xs e)
    (call : ReadCall pc_fieldScan app_fieldScan (scan false) r xs y)
    (hw : ∀ w ∈ xs, w.toNat ≤ 20000001) :
    2000000000 ≤ y.1.toNat ↔ 2000000000 ≤ (r 14).toNat ∧ Clear (params r) xs 0 := by
  have h := minimum_iff (minimum_image call (planned_image p).1 hw) 2000000000
  simpa only [List.forall_mem_cons,all_clear] using h

theorem first_gap (c : Config) (xs : List W) (d : Nat)
    (h : 20000001 ∈ xs) : ∃ q ∈ scores c xs d, q.1 = 0 := by
  induction xs generalizing d with
  | nil => contradiction
  | cons w ws ih =>
    rcases List.mem_cons.mp h with eq|mem
    · subst w
      exact ⟨_,List.mem_cons_self,rfl⟩
    · obtain ⟨q,m,z⟩ := ih (d+c.stride) mem
      exact ⟨q,List.mem_cons_of_mem _ m,z⟩

theorem gap_image {r xs y e} (p : Planned r xs e)
    (call : ReadCall pc_fieldScan app_fieldScan (scan false) r xs y)
    (hw : ∀ w ∈ xs, w.toNat ≤ 20000001) (gap : 20000001 ∈ xs) : y.1 = 0 := by
  obtain ⟨q,m,z⟩ := first_gap (params r) xs 0 gap
  have h := (minimum_image call (planned_image p).1 hw).1 q (List.mem_cons_of_mem _ m)
  exact UInt32.toNat_inj.mp (show y.1.toNat = 0 from Nat.eq_zero_of_le_zero (by rw [z] at h;exact h))

-- Offset supplied as the raw binary32 handed to the P4. The input
-- domain is expressed in exact grid cells relative to the stored origin.
def magBits (w : W) := w.toNat % 2147483648
def gridDen (w : W) := denominator (magBits w)
def gridNum (w : W) :=
  let d := gridDen w
  let n := significand (magBits w)
  if w.toNat < 2147483648 then 65536*d+n else 65536*d-n

def GridInput (w : W) :=
  exponent (magBits w) ≤ 144 ∧
    (if w.toNat < 2147483648 then significand (magBits w) < 65536*gridDen w
     else significand (magBits w) ≤ 65536*gridDen w)

theorem grid_image {w y} (q : On pc_quant app_quant quant [w,1,65536] y)
    (h : GridInput w) : Down (gridDen w) y.1.toNat (gridNum w) ∧ y.1.toNat ≤ 131071 := by
  obtain ⟨x,c,args⟩ := q
  simp at args
  have e := quant_image c
  simp only [args,UInt32.reduceToNat,Nat.mul_one] at e
  specialize e (by decide) (by decide) h.1
  have pos : 0 < gridDen w := Nat.pow_pos (by decide)
  have domain := h.2
  have fit : gridNum w < 131072*gridDen w := by
    unfold gridNum
    split at domain <;> rename_i hh <;> simp only [hh,↓reduceIte] <;> omega
  have upper : Down (gridDen w) y.1.toNat (gridNum w) := by
    apply And.left (b := Up (gridDen w) y.2.toNat (gridNum w) ∧
      y.2.toNat*gridDen w < gridNum w + gridDen w ∧ y.1.toNat ≤ y.2.toNat ∧
      y.2.toNat ≤ y.1.toNat+1)
    apply e
    change (if w.toNat < 2147483648 then
      65536*gridDen w+significand (magBits w) ≤ 4294967295*gridDen w
      else significand (magBits w) ≤ 65536*gridDen w)
    split at domain <;> rename_i hh <;> simp only [hh,↓reduceIte] <;> omega
  refine ⟨upper,?_⟩
  have small := Nat.lt_of_le_of_lt upper.1 fit
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right small)
end GlideRV
