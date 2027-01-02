import rv32.glide.ListedFind
open P4
namespace GlideRV.Bridge.Glue.Flow.Listed
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {r : Bytes} {d : State} {lib : Geo.ROM}

def resultOffset (r : Bytes) (s : State) :=
  if Geo.requests r s then some 920 else (findField r (selected s)).map addressOf

-- The actual exit of the coordinate run is the input of the search.
-- A direct destination carries the same state straight to the judge.
def Reached (p : Platform) (σ : Nat → W) (code : Code) (lib : Geo.ROM)
    (s t : State) (r : Bytes) : Prop :=
  ∃ a, Geo.Steps p σ code lib s a (Geo.cost s) ∧
    (if Geo.requests r s then t = a else a.pc = searchBlock.pc ∧ Walk p σ code a t) ∧
    Geo.Fixed s t ∧ Geo.Frame s t ∧ SameResult (view t) r ∧ Exit t (resultOffset r s)

theorem same_result (h : Geo.Map p s) (same : SameResult (view s) r)
    (f : Geo.Fixed s t) (m : Geo.Frame s t) : SameResult (view t) r := by
  intro i hi
  rw [view,f.data,m _ (h.result i hi)]
  exact same i hi

theorem select (q : Geo.Checkpoint p σ code lib s d)
    (inst : Installed code) (map : Access p s) (h : Geo.Map p s)
    (same : SameResult (view s) r) (cap : (sizeWord r).toNat ≤ 12) :
    ∃ t, Reached p σ code lib s t r := by
  obtain ⟨a,run,f,m,done⟩ := q.finish
  have fixed := q.fixed.join f
  have frame : Geo.Frame s a := fun k hk => by rw [m];exact q.frame k hk
  have slot := same_result h same fixed frame
  simp only [Geo.from_post same] at done
  by_cases yes : Geo.requests r s
  · rw [ite_eq_left yes] at done
    refine ⟨a,a,run,by rw [ite_eq_left yes],fixed,frame,slot,?_⟩
    rw [resultOffset,ite_eq_left yes,Exit,fixed.data]
    exact done
  · rw [ite_eq_right yes] at done
    have id : selected a = selected s := Geo.panel_id h fixed frame
    have bound : count a = sizeWord r := slot.word 412 (by decide)
    obtain ⟨t,path,keep,exit⟩ := find σ inst done (map.move fixed) (by rw [bound];exact cap)
    refine ⟨t,a,run,?_,fixed.join keep.toFixed,?_,?_,?_⟩
    · rw [ite_eq_right yes];exact ⟨done,path⟩
    · exact fun k hk => by rw [keep.mem];exact frame k hk
    · rw [keep.same.1];exact slot
    · rw [resultOffset,ite_eq_right yes]
      rw [id,slot.find _ cap] at exit
      exact exit

theorem composed {e : Environment} {post m : Bytes}
    (input : Geo.Result p σ code lib e m post s d)
    (cfg : Geo.Config p σ code lib e s (load32 m current))
    (inst : Installed code) (map : Access p s) (cap : (sizeWord (Work.capture post)).toNat ≤ 12) :
    ∃ t, Reached p σ code lib s t (Work.capture post) ∧
      choice d = (resultOffset (Work.capture post) s).filter
        (fun k => visibleHeight (load32 (Work.capture post) (UInt32.ofNat k+12))) ∧
      Decision p σ code e m post d := by
  obtain ⟨t,reached⟩ := select input.route inst map cfg.map input.same cap
  exact ⟨t,reached,input.selected,input.decision⟩

end GlideRV.Bridge.Glue.Flow.Listed
