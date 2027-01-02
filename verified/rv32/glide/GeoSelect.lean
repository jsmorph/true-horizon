import rv32.glide.GeoRoute
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

-- The specification consults the published bytes and original panel inputs.
-- It never reads a comparison return register.
def requests (r : Bytes) (s : State) :=
  r 896 ≠ 0 ∧
  Near (readPair r 904) (active s false) ∧ Near (readPair r 912) (active s true)
instance (r : Bytes) (s : State) : Decidable (requests r s) := by unfold requests;infer_instance

def selectField (r : Bytes) (s : State) :=
  let id := half (panelAt s) 896
  let found := if requests r s then some 920 else (findField r id).map (fun i => 416+40*i)
  found.filter (fun k => visibleHeight (load32 r (UInt32.ofNat k+12)))

variable {r m post : Bytes} {d : State} {b : Channel.Box Bytes}

theorem from_slot (same : SameResult (view s) r) (east : Bool) :
    sample s east = readPair r (object east) := by
  rw [sample,readPair,readPair,←same.word _ (by cases east <;> decide +kernel),
    ←same.word (object east+4) (by cases east <;> decide +kernel)]
  simp only [view,load32,UInt32.add_assoc]

theorem from_post (same : SameResult (view s) r) :
    Matches s ↔ requests r s := by
  rw [Matches,requests,close,close,same 896 (by decide),from_slot same,from_slot same];rfl

theorem panel_id (h : Map p s) (f : Fixed s d) (m : Frame s d) :
    half (panelAt d) 896 = half (panelAt s) 896 := by
  simp only [half,panelAt,f.pane]
  rw [m _ (h.panel 896 (by decide) (by decide)),m _ (h.panel (896+1) (by decide) (by decide))]

theorem Checkpoint.selection (q : Checkpoint p σ code lib s d)
    (h : Map p s) (same : SameResult (view s) r) :
    judgedField r (half (panelAt d) 896) (direction d) = selectField r s := by
  have iff' := q.sign.trans (from_post same)
  have diff : direction d < 0x80000000 ↔ ¬requests r s := by
    rw [←iff',UInt32.not_le]
  rw [panel_id h q.fixed q.frame,judgedField,locate,selectField]
  by_cases yes : requests r s
  · rw [ite_eq_right (mt diff.mp (fun no => no yes)),ite_eq_left yes]
    simp [Option.filter,guard];split <;> rfl
  · rw [ite_eq_left (diff.mpr yes),ite_eq_right yes]
    cases findField r (half (panelAt s) 896) <;> simp [Option.filter,guard]
    split <;> rfl

-- No listed offset 416 + 40*i can equal the separate destination at 920.
theorem only_target (picked : selectField r s = some 920) : requests r s := by
  apply Classical.byContradiction
  intro no
  simp only [selectField,ite_eq_right no] at picked
  have eq := (Option.filter_eq_some_iff.mp picked).1
  obtain ⟨i,_,bad⟩ := Option.map_eq_some_iff.mp eq
  omega

theorem retained (h : Map p s) (base : regs s 18 = load32 m current)
    (stable : Kept m s) (q : Checkpoint p σ code lib s d) : Kept m d := by
  intro i hi
  rw [q.frame _ (by rw [←base];exact h.result i hi),stable i hi]

theorem at_reader (base : regs s 18 = load32 m current)
    (stable : Kept m s) (held : Held m b r) : SameResult (view s) r := by
  intro i hi
  rw [view,base,stable i hi,held.data i hi]

end GlideRV.Bridge.Glue.Flow.Geo
