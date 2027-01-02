import rv32.glide.GeoBranch
open P4
namespace GlideRV.Bridge.Glue.Flow.Geo
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

def close (s : State) (east : Bool) := Near (sample s east) (active s east)
instance (s : State) (east : Bool) : Decidable (close s east) := by unfold close;infer_instance

def Matches (s : State) := view s 896 ≠ 0 ∧ close s false ∧ close s true
instance (s : State) : Decidable (Matches s) := by unfold Matches;infer_instance

def prefixSteps (s : State) : Nat :=
  if (view s 896) = 0 then 0 else if close s false then 42 else 24

def cost (s : State) : Nat :=
  if (view s 896) = 0 then 2 else if close s false then (if close s true then 44 else 43) else 25

structure Checkpoint (p : Platform) (σ : Nat → W) (code : Code) (lib : ROM)
    (s d : State) : Prop where
  run : Steps p σ code lib s d (prefixSteps s)
  entry : Entry d
  fixed : Fixed s d
  frame : Frame s d
  sign : 0x80000000 ≤ direction d ↔ Matches s
  finish : ∃ u, Steps p σ code lib s u (cost s) ∧ Fixed d u ∧ u.mem = d.mem ∧
    (if Matches s then u.pc = judgeGate.pc ∧ regs u 20 = regs s 18+920 else u.pc = searchBlock.pc)

theorem route (σ : Nat → W) (loaded : Loaded code) (arith : Arithmetic lib)
    (pc : s.pc = absentFork.pc) (h : Map p s) :
    ∃ d, Checkpoint p σ code lib s d := by
  have first := presence σ lib loaded pc h
  have same : Fixed s (flagged s) := ⟨rfl,rfl,rfl,rfl,rfl⟩
  by_cases empty : view s 896 = 0
  · have miss : ¬Matches s := fun x => x.1 empty
    refine ⟨s,?_,.inr (.inl ⟨pc,empty⟩),⟨rfl,rfl,rfl,rfl,rfl⟩,fun _ _ => rfl,?_,
      flagged s,?_,same,rfl,?_⟩
    · rw [prefixSteps,ite_eq_left empty];rfl
    · rw [direction,pc,ite_eq_right shortcuts_code.2.2.2.1,iff_false_intro miss];decide
    · rw [cost,ite_eq_left empty];exact first
    · rw [ite_eq_right miss,flagged,ite_eq_left empty]
  have beginLat : (flagged s).pc = front false := by rw [flagged,ite_eq_right empty]
  obtain ⟨a,one,pa,fa,ma,x,ka⟩ :=
    axis σ lib false loaded beginLat ((h.args false).move same) (by simp) h.limit
      (fun _ => h.limit_loaded)
  have tra : Steps p σ code lib s a 24 := first.join one
  have fixed := same.join fa
  have frame : Frame s a := frame_spill (s:=s) (east:=false) (v:=residual lib s false) ma
  have test : 0x80000000 ≤ regs a 10 ↔ close s false := by
    rw [x,comparison arith];rfl
  have step := sign_branch p σ lib false loaded pa
  have keep : Fixed a (fork a) := ⟨rfl,rfl,rfl,rfl,rfl⟩
  by_cases lat : close s false
  · have ok := test.mpr lat
    have start : (fork a).pc = front true := by
      rw [fork,ite_eq_right (UInt32.not_lt.mpr ok),pa];rfl
    have prior := fixed.join keep
    obtain ⟨left,right⟩ := longitude h prior frame
    obtain ⟨b,two,pb,fb,mb,y,_⟩ := axis σ lib true loaded start ((h.args true).move prior)
      (fun _ => ka) h.limit (by simp)
    have trb : Steps p σ code lib s b 42 := (tra.join step).join two
    have all := prior.join fb
    have last : 0x80000000 ≤ regs b 10 ↔ close s true := by
      rw [y,left,right,comparison arith];rfl
    refine ⟨b,?_,.inl pb,all,Frame.join (t:=fork a) frame prior (frame_spill mb),?_,?_⟩
    · rw [prefixSteps,ite_eq_right empty,ite_eq_left lat];exact trb
    · have here : b.pc = targetFork.pc := pb
      rw [direction,ite_eq_left here,last,Matches]
      exact ⟨fun z => ⟨empty,lat,z⟩,fun z => z.2.2⟩
    · rw [cost,ite_eq_right empty,ite_eq_left lat]
      by_cases lon : close s true
      · obtain ⟨u,endStep,endPC,f,m,field⟩ := hit p σ lib loaded pb (last.mpr lon)
        rw [ite_eq_left lon]
        refine ⟨u,trb.join endStep,f,m,?_⟩
        rw [ite_eq_left (show Matches s from ⟨empty,lat,lon⟩)]
        exact ⟨endPC,by rw [field,all.data]⟩
      · have miss : ¬Matches s := fun z => lon z.2.2
        have no := UInt32.not_le.mp (mt last.mp lon)
        rw [ite_eq_right lon]
        refine ⟨fork b,trb.join (sign_branch p σ lib true loaded pb),
          ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
        rw [ite_eq_right miss,fork,ite_eq_left no]
  · have miss : ¬Matches s := fun z => lat z.2.1
    have no := UInt32.not_le.mp (mt test.mp lat)
    have zero := (latitude_image pa no).2
    refine ⟨a,?_,.inr (.inr ⟨pa,no⟩),fixed,frame,?_,fork a,?_,keep,rfl,?_⟩
    · rw [prefixSteps,ite_eq_right empty,ite_eq_right lat];exact tra
    · rw [zero,iff_false_intro miss];decide
    · rw [cost,ite_eq_right empty,ite_eq_right lat];exact tra.join step
    · rw [ite_eq_right miss,fork,ite_eq_left no]

end GlideRV.Bridge.Glue.Flow.Geo
