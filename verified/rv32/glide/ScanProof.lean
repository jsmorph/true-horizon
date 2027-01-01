import rv32.glide.Scan
namespace GlideRV.Stream
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def flag (p : Prop) [Decidable p] : W := if p then 1 else 0
theorem both (p q : Prop) [Decidable p] [Decidable q] :
    flag p * flag q = flag (p ∧ q) := by by_cases h : p <;> simp [flag,h]
theorem invert (x y : W) : 1-bit x y = flag (x.toNat ≥ y.toNat) := by
  simp only [bit,UInt32.lt_iff_toNat_lt,flag]
  split <;> split <;> first | rfl | omega

theorem lower (x y : W) : (select (bit x y) x y).toNat = min x.toNat y.toNat := by
  simp only [bit,UInt32.lt_iff_toNat_lt]
  split <;> simp only [yes,no] <;> omega

theorem onePoint (ray : Bool) (c : Config) (D : W) (height ground need due w prev loc : W)
    (hd : height.toNat = 2000000000 + 20*c.a - 2*(D.toNat*c.v))
    (hg : ground.toNat = 20*w.toNat) (hn : need.toNat = min D.toNat 2000*c.r)
    (hu : due.toNat = min need.toNat 600000)
    (hl : Limits c D.toNat) (hw : w.toNat ≤ 20000001) (active : ray = true → loc.toNat ≤ 1) :
    let y := update ray D height ground need due (bit w 20000001) prev loc
    (y.1.toNat,y.2.toNat) = next ray c D.toNat w.toNat (prev.toNat,loc.toNat) := by
  obtain ⟨_,_,hr,_,_,loss⟩ := hl
  have nb := Nat.mul_le_mul (Nat.min_le_right D.toNat 2000) hr
  have room : (height-ground).toNat = height.toNat-20*w.toNat := by
    rw [UInt32.toNat_sub]; omega
  have known : bit w 20000001 = flag (w.toNat ≤ 20000000) := by
    simp only [bit,flag,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]
    split <;> split <;> first | rfl | omega
  have value : ((height-ground-due)*bit w 20000001).toNat =
      if w.toNat ≤ 20000000 then height.toNat-20*w.toNat-due.toNat else 0 := by
    rw [known,flag]
    split
    · rw [UInt32.mul_one,UInt32.toNat_sub,room]; have := height.toNat_lt; omega
    · simp
  cases ray
  · have pick (score : W) :
        ((select (bit score prev) score prev).toNat,(select (bit score prev) D loc).toNat) =
        if score.toNat < prev.toNat then (score.toNat,D.toNat) else (prev.toNat,loc.toNat) := by
      simp only [bit,UInt32.lt_iff_toNat_lt];split <;> simp
    simp only [update,next,Bool.false_eq_true,↓reduceIte,pick,value,hd,hu,hn]
  · have mark : loc = flag (loc.toNat = 1) := by
      have hb := active rfl
      unfold flag
      split <;> simp only [← UInt32.toNat_inj,UInt32.reduceToNat] <;> omega
    have due' : (due+2000000000).toNat = 2000000000+due.toNat := by
      rw [UInt32.toNat_add];simp only [UInt32.reduceToNat];omega
    have need' : (need+2000000000).toNat = 2000000000+need.toNat := by
      rw [UInt32.toNat_add];simp only [UInt32.reduceToNat];omega
    have gate (p : Prop) [Decidable p] : loc * flag p = flag (loc.toNat = 1 ∧ p) := by
      exact (congrArg (· * flag p) mark).trans (both _ _)
    simp only [update,next,↓reduceIte,invert,known,due',need',room,gate,both,
      UInt32.reduceToNat,hd,hu,hn,and_assoc]
    have pick (ok good : Prop) [Decidable ok] [Decidable good] :
        ((select (flag (good ∧ ok)) D prev).toNat,(flag ok).toNat) =
        if ok then (if good then D.toNat else prev.toNat,1) else (prev.toNat,0) := by
      by_cases i : ok <;> by_cases j : good <;> simp [flag,i,j]
    exact pick _ _

theorem advance (ray : Bool) (c : Config) (d : Nat) (r : Regs) (w : W)
    (st : StateOK c d r) (hl : Limits c (d+c.stride)) (hw : w.toNat ≤ 20000001)
    (active : ray = true → (r 15).toNat ≤ 1) :
    let s := cycle (scan ray) r w
    StateOK c (d+c.stride) s ∧ answer s = next ray c (d+c.stride) w.toNat (answer r) := by
  obtain ⟨z,hd,ha,hv,hr,hs⟩ := st
  have domain := hl
  obtain ⟨_,_,reserve,_,distance,loss⟩ := hl
  obtain ⟨a,b,e,f,g,h,y⟩ := cycle_eq ray r w z
  let D := r 5+r 13
  have eq : D.toNat = d+c.stride := by
    rw [show D = _ from rfl,UInt32.toNat_add,hd,hs];omega
  have hi : (r 10-D*r 11).toNat = 2000000000+20*c.a-2*(D.toNat*c.v) := by
    rw [UInt32.toNat_sub,UInt32.toNat_mul,hv,Nat.mul_left_comm D.toNat,eq]
    have := (r 10).toNat_lt
    omega
  have ge : (w*20).toNat = 20*w.toNat := by
    simp only [UInt32.toNat_mul,UInt32.reduceToNat];omega
  let n := select (bit D 2000) D 2000 * r 12
  have ne : n.toNat = min D.toNat 2000*c.r := by
    have bound := Nat.mul_le_mul (Nat.min_le_right D.toNat 2000) reserve
    unfold n
    rw [UInt32.toNat_mul,lower,hr];simp only [UInt32.reduceToNat];omega
  have de : (select (bit 600000 n) 600000 n).toNat = min n.toNat 600000 := by
    rw [lower,Nat.min_comm];rfl
  dsimp only
  refine ⟨⟨a,by rw [b];exact eq,by rw [e,ha],by rw [f,hv],by rw [g,hr],by rw [h,hs]⟩,?_⟩
  have step := onePoint ray c D _ _ _ _ _ (r 14) (r 15) hi ge ne de (by rw [eq]; exact domain) hw active
  rw [eq] at step
  unfold answer
  rw [(Prod.mk.inj y).1,(Prod.mk.inj y).2]
  exact step

theorem all_points (ray : Bool) (c : Config) (xs : List W) (d : Nat) (r : Regs)
    (st : StateOK c d r) (hl : Limits c (d+xs.length*c.stride))
    (hw : ∀ w ∈ xs, w.toNat ≤ 20000001) (active : ray = true → (r 15).toNat ≤ 1) :
    answer (xs.foldl (cycle (scan ray)) r) = sweep ray c xs d (answer r) := by
  induction xs generalizing d r with
  | nil => rfl
  | cons w xs ih =>
    rw [List.length_cons,Nat.succ_mul,show d+(xs.length*c.stride+c.stride) =
      d+c.stride+xs.length*c.stride by omega] at hl
    have limit : Limits c (d+c.stride) :=
      ⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2.1,Nat.le_trans (Nat.le_add_right _ _) hl.2.2.2.2.1,
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hl.2.2.2.2.2⟩
    obtain ⟨st',ans⟩ := advance ray c d r w st limit (hw w (by simp)) active
    have af : ray = true → (cycle (scan ray) r w 15).toNat ≤ 1 := by
      intro yes
      have h := congrArg Prod.snd ans
      rw [yes] at h ⊢
      change (answer (cycle (scan true) r w)).2 ≤ 1
      rw [h]
      unfold next
      simp only [↓reduceIte]
      split <;> simp
    rw [List.foldl_cons,ih _ _ st' hl (fun _ h => hw _ (List.mem_cons_of_mem _ h)) af,ans,sweep]

def ScanRule (ray : Bool) (r : Regs) (xs : List W) (y : W × W) : Prop :=
  Limits (params r) (xs.length*(r 13).toNat) →
  (∀ w ∈ xs, w.toNat ≤ 20000001) →
    (y.1.toNat,y.2.toNat) = sweep ray (params r) xs 0 (seed ray r)

theorem scan_correct (ray : Bool) (r : Regs) (xs : List W) (z : r 0 = 0) :
    let y := compute (scan ray) r xs
    ScanRule ray r xs (y 10,y 11) := by
  intro y hl hw
  obtain ⟨st,ans⟩ := init_eq ray r z hl.1 hl.2.1
  have active : ray = true → (evaluate (scan ray).start r 15).toNat ≤ 1 := by
    intro yes
    have a := congrArg Prod.snd ans
    simp [answer,yes,seed] at a
    rw [yes,a];exact Nat.le_refl _
  unfold y compute
  rw [finish_eq,all_points ray (params r) xs 0 _ st (by rw [Nat.zero_add];exact hl) hw active,ans]
end GlideRV.Stream
