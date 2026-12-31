module
public import checks.Track
public import checks.Curve
public import checks.Descent
public import LeanExe.Pipeline.FileBytes

@[expose] public section
namespace Horizon.FinalPath
open Wasm

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

-- The last leg ends at the threshold. State the handoff as calls to the
-- decoded programs. No equality with independently supplied distances
-- is assumed at the vertical boundary.
structure Connected (line arc vertical : Wasm.Module) : Prop where
  straight : ∀ e s (x y u v a k h : UInt64),
    x.toNat ≤ 400000000 → y.toNat ≤ 400000000 → u.toNat ≤ 2000000 → v.toNat ≤ 2000000 →
    a.toNat ≤ 2000000000 → k.toNat ≤ 1000000 → h.toNat ≤ 200000000 →
    ∃ (p : UInt64 × UInt64) (q : UInt64 × UInt64 × UInt64),
      Call line e s "trackLine" (x,y,u,v) p ∧
      Call vertical e s "pathProfile" ((0 : UInt64),p.2,a,k,h) q ∧
      LineModel x y u v p ∧ LineAccuracy x y u v p ∧
      ProfileModel 0 p.2.toNat a.toNat k.toNat h.toNat q ∧
      q.1.toNat = p.2.toNat/1000000 ∧
      (trackWord p.2 ≤ 0 → q.2.1 = h)
  curved : ∀ e s (b f p r u v a k h : UInt64), b.toNat < 360000 → f.toNat < 360000 →
    p.toNat < 360000 → u.toNat ≤ 200000000 → v.toNat ≤ 200000000 →
    a.toNat ≤ 2000000000 → k.toNat ≤ 1000000 → h.toNat ≤ 200000000 →
    ∃ (z : UInt64 × UInt64 × UInt64) (d : UInt64) (q : UInt64 × UInt64 × UInt64),
      Call arc e s "arcFrame" (b,f,p,r,u,v) z ∧ Call arc e s "arcDistance" (u,z.2.2) d ∧
      Call vertical e s "pathProfile" (d,(400000000000000 : UInt64),a,k,h) q ∧
      ArcModel b f p r u v z ∧ ArcAccuracy u.toNat z.2.2.toNat d.toNat ∧
      ArcDistance u.toNat z.2.2.toNat d.toNat ∧ d.toNat ≤ 2000000000 ∧
      ProfileModel d.toNat 400000000000000 a.toNat k.toNat h.toNat q ∧
      q.1.toNat = 400000000+d.toNat ∧
      (z.2.2.toNat ≤ 360000 → q.1.toNat = 400000000 ∧ q.2.1 = h)

theorem connect {l c m : Wasm.Module} (tl : Track.Behavior l)
    (tc : Curve.Behavior c) (tm : Descent.API m) : Connected l c m where
  straight e s x y u v a k h hx hy hu hv ha hk hh := by
    obtain ⟨p,call,model,acc⟩ := tl.projection e s x y u v hx hy hu hv
    have bnd : p.2.toNat ≤ 800000000000000 := by
      have xu := track_prod_spec x u hx hu
      have yv := track_prod_spec y v hy hv
      have along := model.2
      unfold trackWord at along
      omega
    have spec := path_profile_spec 0 p.2 a k h bnd ha hk hh
    have valid := spec.2 (by decide)
    refine ⟨p,_,call,tm.pathProfile.call e s (0,p.2,a,k,h),model,acc,spec,?_,?_⟩
    · simpa using valid.1
    · intro before
      unfold trackWord at before
      apply UInt64.toNat_inj.mp
      apply valid.2.2.2
      simp
      omega
  curved e s b f p r u v a k h hb hf hp hu hv ha hk hh := by
    obtain ⟨z,d,frame,dist,model,rule,acc,zero⟩ := tc.route e s b f p r u v hb hf hp hu hv
    have len := model.2.2.1
    have prod := Nat.mul_le_mul hu (show z.2.2.toNat-360000 ≤ 360000 by omega)
    have upper : d.toNat ≤ 2000000000 := by have := rule.2.1; omega
    have spec := path_profile_spec d 400000000000000 a k h (by decide) ha hk hh
    have valid := spec.2 upper
    refine ⟨z,d,_,frame,dist,tm.pathProfile.call e s (d,400000000000000,a,k,h),
      model,acc,rule,upper,spec,?_,?_⟩
    · simpa [Nat.add_comm] using valid.1
    · intro past
      have de : d.toNat = 0 := by rw [zero past]; rfl
      constructor
      · simpa [de] using valid.1
      · exact UInt64.toNat_inj.mp (valid.2.2.2 (by rw [de]; decide))

-- For any two forward samples, the distance and altitude cannot rise.
-- The altitude may fall by at most 2 milli-ft per micro-NM, including
-- rounding. Speeds and lateral offsets may differ between the samples.
abbrev Output := UInt64 × UInt64 × UInt64

def DescentBound (x y : Output) : Prop :=
  y.1.toNat ≤ x.1.toNat ∧ y.2.1.toNat ≤ x.2.1.toNat ∧
  x.2.1.toNat - y.2.1.toNat ≤ 2*(x.1.toNat - y.1.toNat)

theorem descending {l j p q a v w h : Nat} {x y : Output}
    (hx : ProfileModel l p a v h x) (hy : ProfileModel j q a w h y)
    (hl : l ≤ 2000000000) (hj : j ≤ 2000000000) (ha : a ≤ 2000000000)
    (le : y.1.toNat ≤ x.1.toNat) : DescentBound x y := by
  obtain ⟨dx,ex,_⟩ := hx.2 hl
  obtain ⟨dy,ey,_⟩ := hy.2 hj
  rw [← dx] at ex
  rw [← dy] at ey
  let m := x.1.toNat-400000000
  let n := y.1.toNat-400000000
  have sub : n ≤ m := Nat.sub_le_sub_right le _
  have lo := Nat.mul_le_mul_right a sub
  have hi := Nat.mul_le_mul (show m-n ≤ x.1.toNat-y.1.toNat by unfold m n; omega) ha
  rw [Nat.sub_mul] at hi
  unfold m n at lo hi
  unfold DescentBound
  omega

structure Progress (line arc vertical : Wasm.Module) : Prop where
  straight : ∀ e s (x y X Y u v a k K h : UInt64),
    x.toNat ≤ 400000000 → y.toNat ≤ 400000000 → X.toNat ≤ 400000000 → Y.toNat ≤ 400000000 →
    u.toNat ≤ 2000000 → v.toNat ≤ 2000000 → a.toNat ≤ 2000000000 →
    k.toNat ≤ 1000000 → K.toNat ≤ 1000000 → h.toNat ≤ 200000000 →
    shiftPos x * shiftUnit u + shiftPos y * shiftUnit v ≤
      shiftPos X * shiftUnit u + shiftPos Y * shiftUnit v →
    ∃ (p P : UInt64 × UInt64) (q Q : Output),
      Call line e s "trackLine" (x,y,u,v) p ∧
      Call vertical e s "pathProfile" ((0 : UInt64),p.2,a,k,h) q ∧
      Call line e s "trackLine" (X,Y,u,v) P ∧
      Call vertical e s "pathProfile" ((0 : UInt64),P.2,a,K,h) Q ∧ DescentBound q Q
  curved : ∀ e s (b f p P r u v V a k K h : UInt64), b.toNat < 360000 → f.toNat < 360000 →
    p.toNat < 360000 → P.toNat < 360000 → u.toNat ≤ 200000000 →
    v.toNat ≤ 200000000 → V.toNat ≤ 200000000 → a.toNat ≤ 2000000000 →
    k.toNat ≤ 1000000 → K.toNat ≤ 1000000 → h.toNat ≤ 200000000 →
    turnNat b.toNat p.toNat r ≤ turnNat b.toNat P.toNat r →
    2 * turnNat b.toNat P.toNat r ≤ 360000 + turnNat b.toNat f.toNat r →
    ∃ (z Z : Output) (d D : UInt64) (q Q : Output),
      Call arc e s "arcFrame" (b,f,p,r,u,v) z ∧ Call arc e s "arcDistance" (u,z.2.2) d ∧
      Call vertical e s "pathProfile" (d,(400000000000000 : UInt64),a,k,h) q ∧
      Call arc e s "arcFrame" (b,f,P,r,u,V) Z ∧ Call arc e s "arcDistance" (u,Z.2.2) D ∧
      Call vertical e s "pathProfile" (D,(400000000000000 : UInt64),a,K,h) Q ∧ DescentBound q Q

theorem progress {l c m : Wasm.Module} (t : Connected l c m) : Progress l c m where
  straight e s x y X Y u v a k K h hx hy hX hY hu hv ha hk hK hh le := by
    obtain ⟨p,q,b,d,line,_,prof,dist,_⟩ := t.straight e s x y u v a k h hx hy hu hv ha hk hh
    obtain ⟨P,Q,B,D,other,_,spec,last,_⟩ := t.straight e s X Y u v a K h hX hY hu hv ha hK hh
    refine ⟨p,P,q,Q,b,d,B,D,descending prof spec (by decide) (by decide) ha ?_⟩
    have h1 := line.2
    have h2 := other.2
    unfold trackWord at h1 h2
    omega
  curved e s b f p P r u v V a k K h hb hf hp hP hu hv hV ha hk hK hh le bound := by
    obtain ⟨z,d,q,x,y,j,line,_,rule,lim,prof,dist,_⟩ :=
      t.curved e s b f p r u v a k h hb hf hp hu hv ha hk hh
    obtain ⟨Z,D,Q,X,Y,J,other,_,rule',lim',spec,last,_⟩ :=
      t.curved e s b f P r u V a K h hb hf hP hu hV ha hK hh
    refine ⟨z,Z,d,D,q,Q,x,y,j,X,Y,J,descending prof spec lim lim' ha ?_⟩
    have ang : Z.2.2.toNat ≤ z.2.2.toNat := by
      have h1 := line.2.2
      have h2 := other.2.2
      unfold Remaining at h1 h2
      omega
    have prod := Nat.mul_le_mul_left u.toNat (Nat.sub_le_sub_right ang 360000)
    have lo := rule.2.2
    have hi := rule'.2.1
    omega

-- At an exact shared fix both kinds of incoming leg contribute zero.
-- Removing that leg preserves the accumulated word and the full profile,
-- even for a missing or overlong suffix. No assumption on its length.
def Handoff (line arc vertical : Wasm.Module) : Prop :=
  ∀ e s (u v b f r radius x a k h : UInt64) (xs : List UInt64),
    u.toNat ≤ 2000000 → v.toNat ≤ 2000000 → b.toNat < 360000 →
    f.toNat < 360000 → radius.toNat ≤ 200000000 → x.toNat ≤ 800000000000000 →
    a.toNat ≤ 2000000000 → k.toNat ≤ 1000000 → h.toNat ≤ 200000000 →
    ∃ (p : UInt64 × UInt64) (z : Output) (l : UInt64) (q : Output),
      Call line e s "trackLine" ((200000000,200000000,u,v) : UInt64 × UInt64 × UInt64 × UInt64) p ∧
      Call vertical e s "legLength" p.2 (0 : UInt64) ∧
      Call arc e s "arcFrame" (b,f,f,r,radius,radius) z ∧
      Call arc e s "arcDistance" (radius,z.2.2) (0 : UInt64) ∧
      Descent.LegCalls vertical e s xs l ∧ Descent.LegCalls vertical e s (0::xs) l ∧
      Call vertical e s "pathProfile" (l,x,a,k,h) q ∧
      ProfileModel (xs.map UInt64.toNat).sum x.toNat a.toNat k.toNat h.toNat q

theorem handoff {l c m : Wasm.Module} (tl : Track.Behavior l)
    (tc : Curve.Behavior c) (tm : Descent.API m) : Handoff l c m := by
  intro e s u v b f r radius x a k h xs hu hv hb hf hr hx ha hk hh
  obtain ⟨p,project,model,_⟩ := tl.projection e s 200000000 200000000 u v (by decide) (by decide) hu hv
  obtain ⟨d,length,rule⟩ := tm.behavior.straight e s p.2
  have origin : shiftPos 200000000 = 0 := by decide
  have along := model.2
  simp only [origin,zero_mul,zero_add,neg_zero,trackWord] at along
  have zero : d = 0 := UInt64.toNat_inj.mp (by simp only [UInt64.reduceToNat]; omega)
  obtain ⟨z,D,frame,dist,arc,_,_,past⟩ := tc.route e s b f f r radius radius hb hf hf hr hr
  have hit := arc.2.2.2.1 (Nat.le_refl _)
  have exitZero := past (by omega)
  obtain ⟨sum,q,legs,profile,total,spec⟩ := tm.behavior.profile e s xs x a k h hx ha hk hh
  have same : appendLeg 0 sum = sum := by
    apply UInt64.toNat_inj.mp
    rw [append_leg_spec]
    simp only [UInt64.reduceToNat]
    omega
  rw [zero] at length
  rw [exitZero] at dist
  have step := tm.appendLeg.call e s ((0,sum) : UInt64 × UInt64)
  change Call m e s "appendLeg" ((0,sum) : UInt64 × UInt64) (appendLeg 0 sum) at step
  rw [same] at step
  exact ⟨p,z,sum,q,project,length,frame,dist,legs,⟨sum,legs,step⟩,profile,spec⟩

-- These are the actual three checked-in binaries. The individual file
-- certificates also check the fresh build against them byte for byte.
theorem artifact :
    ∃ l c m : Wasm.Module,
      Encoding.decode (binary_file% "../dist/track.wasm") = .ok l ∧
      Encoding.decode (binary_file% "../dist/curve.wasm") = .ok c ∧
      Encoding.decode (binary_file% "../dist/descent.wasm") = .ok m ∧ Connected l c m ∧ Progress l c m ∧ Handoff l c m := by
  have linked := connect (Track.artifact.decoded _ Track.artifact.roundTrip).2
      (Curve.artifact.decoded _ Curve.artifact.roundTrip).2
      (Descent.artifact.decoded _ Descent.artifact.roundTrip).1
  exact ⟨_,_,_,Track.artifact.roundTrip,Curve.artifact.roundTrip,Descent.artifact.roundTrip,
    linked,progress linked,handoff (Track.artifact.decoded _ Track.artifact.roundTrip).2
      (Curve.artifact.decoded _ Curve.artifact.roundTrip).2
      (Descent.artifact.decoded _ Descent.artifact.roundTrip).1⟩

#print axioms artifact
open Lean in
run_cmd do
  for ax in ← collectAxioms ``artifact do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "artifact depends on {ax}"

end Horizon.FinalPath
