import rv32.glide.Reference
open P4
namespace GlideRV
open GlideRV.Stream
set_option maxHeartbeats 1800000

def ReadCall (base : W) (bytes : List UInt8) (l : Loop) (r : Regs) (xs : List W) (y : Pair) :=
  ∃ (p : Platform) (σ : Nat → W) (code : Code) (s t : State),
    Includes (fetch base bytes) code ∧ s.pc = base ∧ Address s ∧ regs s = r ∧
    (regs s 16).toNat = xs.length ∧ ArrayAt p s.mem (regs s 17) xs ∧
    run p σ code (steps l xs.length) s = some t ∧ y = (regs t 10,regs t 11)

theorem readPost {pc bytes l r xs y rule} (proof : Checked pc bytes l rule)
    (h : ReadCall pc bytes l r xs y) : rule r xs y := by
  obtain ⟨p,σ,code,s,t,inc,entry,addr,rfl,hc,arr,ran,rfl⟩ := h
  obtain ⟨u,h,_,_,post⟩ := proof.2 p σ code s xs inc entry addr hc arr
  rw [ran] at h
  cases Option.some.inj h
  exact post

def heightAt (c : Config) (d : Nat) := 2000000000 + 20*c.a - 2*(d*c.v)
def spaceAt (c : Config) (d : Nat) (w : W) := heightAt c d - 20*w.toNat
def ask (c : Config) (d : Nat) := min d 2000*c.r
def passable (c : Config) (d : Nat) (w : W) :=
  w.toNat ≤ 20000000 ∧ heightAt c d ≥ 2130272000 ∧
  spaceAt c d w ≥ 2000000000 + min (ask c d) 600000
instance (c d w) : Decidable (passable c d w) := by unfold passable;infer_instance

-- A maximum over just the prefix before the first unsafe or missing sample.
def furthest (c : Config) : List W → Nat → Nat
  | [], _ => 0
  | w::ws,d =>
    let t := d+c.stride
    if passable c t w then
      max (if spaceAt c t w ≥ 2000000000+ask c t then t else 0) (furthest c ws t)
    else 0

theorem frozen (c : Config) (xs : List W) (d p : Nat) :
    sweep true c xs d (p,0) = (p,0) := by
  induction xs generalizing d with
  | nil => rfl
  | cons _ _ ih => simp [sweep,next,ih]

theorem longest (c : Config) (xs : List W) (d p : Nat) (hp : p ≤ d) :
    (sweep true c xs d (p,1)).1 = max p (furthest c xs d) := by
  induction xs generalizing d p with
  | nil => simp [sweep,furthest]
  | cons w xs ih =>
    let t := d+c.stride
    have eq : next true c t w.toNat (p,1) =
        if passable c t w then (if spaceAt c t w ≥ 2000000000+ask c t then t else p,1)
        else (p,0) := by simp [next,passable,heightAt,spaceAt,ask]
    rw [sweep,eq,furthest]
    change (sweep true c xs t _).1 = max p (if passable c t w then max (if spaceAt c t w ≥ 2000000000+ask c t then t else 0) (furthest c xs t) else 0)
    by_cases h : passable c t w
    · have h' : p ≤ t := by unfold t;omega
      by_cases a : spaceAt c t w ≥ 2000000000 + ask c t
      · simp only [ite_eq_left h,ite_eq_left a,ih t t (by omega)];omega
      · simp only [ite_eq_left h,ite_eq_right a,ih t p h'];omega
    · simp only [ite_eq_right h,frozen];omega

theorem ray_image {r xs y} (call : ReadCall pc_rayScan app_rayScan (scan true) r xs y)
    (hl : Limits (params r) (xs.length*(r 13).toNat)) (hw : ∀ w ∈ xs, w.toNat ≤ 20000001) :
    y.1.toNat = furthest (params r) xs 0 := by
  have h := congrArg Prod.fst (readPost rayScan_file.2.2 call hl hw)
  simpa [seed,longest] using h

abbrev Row := Nat × Nat
def score (c : Config) (d : Nat) (w : W) : Row :=
  (if w.toNat ≤ 20000000 then spaceAt c d w - min (ask c d) 600000 else 0,d)

def scores (c : Config) : List W → Nat → List Row
  | [], _ => []
  | w::ws,d => score c (d+c.stride) w :: scores c ws (d+c.stride)

def Lowest (xs : List Row) (out : Row) :=
  (∀ q ∈ xs, out.1 ≤ q.1) ∧ xs.find? (fun q => q.1 == out.1) = some out

theorem leftmost {p s out : Row} {xs : List Row}
    (h : Lowest ((if s.1 < p.1 then s else p)::xs) out) :
    Lowest (p::s::xs) out := by
  obtain ⟨lo,first⟩ := h
  simp only [List.forall_mem_cons] at lo
  obtain ⟨winner,rest⟩ := lo
  split at winner <;> rename_i h
  · have ne : p.1 ≠ out.1 := by omega
    exact ⟨by simp only [List.forall_mem_cons];exact ⟨by omega,winner,rest⟩,
      by simpa [h,ne] using first⟩
  · refine ⟨by simp only [List.forall_mem_cons];exact ⟨winner,by omega,rest⟩, ?_⟩
    by_cases eq : p.1 = out.1
    · rw [ite_eq_right h] at first;simpa [eq] using first
    have ne : s.1 ≠ out.1 := by omega
    simpa [eq,ne,h] using first

theorem lowestScore (c : Config) (xs : List W) (d : Nat) (p : Row) :
    Lowest (p::scores c xs d) (sweep false c xs d p) := by
  induction xs generalizing d p with
  | nil => simp [Lowest,scores,sweep]
  | cons w xs ih =>
    rw [sweep,scores]
    apply leftmost
    exact ih (d+c.stride) (next false c (d+c.stride) w.toNat p)

theorem minimum_image {r xs y} (call : ReadCall pc_fieldScan app_fieldScan (scan false) r xs y)
    (hl : Limits (params r) (xs.length*(r 13).toNat)) (hw : ∀ w ∈ xs, w.toNat ≤ 20000001) :
    Lowest (((r 14).toNat,0)::scores (params r) xs 0) (y.1.toNat,y.2.toNat) := by
  rw [readPost fieldScan_file.2.2 call hl hw]
  exact lowestScore _ _ _ _

-- Distance holds the row number here. Complement the key to reuse the stable minimum.
def rowKeys : List W → Nat → List Row
  | [],_ => []
  | w::ws,n => (4294967296-w.toNat,n+1)::rowKeys ws (n+1)
def invert (p : Row) : Row := (4294967296-p.2,p.1)
theorem strongest (xs : List W) (n : Nat) (p : Row) (hp : p.2 < 4294967296) :
    Lowest (invert p::rowKeys xs n) (invert (best xs n p)) := by
  induction xs generalizing n p with
  | nil => simp [Lowest,rowKeys,best]
  | cons w xs ih =>
    have hw := w.toNat_lt
    rw [rowKeys,best]
    apply leftmost
    have eq : (4294967296-w.toNat < (invert p).1) ↔ p.2 < w.toNat := by simp [invert];omega
    simp only [eq]
    split
    · exact ih _ (n+1,w.toNat) hw
    · exact ih _ p hp

theorem best_image {r xs y} (call : ReadCall pc_bestScan app_bestScan bestScan r xs y)
    (hl : xs.length ≤ 65535) :
    Lowest ((4294967296,0)::rowKeys xs 0) (invert (y.1.toNat,y.2.toNat)) := by
  rw [readPost bestScan_file.2.2 call hl]
  exact strongest xs 0 (0,0) (by decide)
end GlideRV
