import rv32.glide.GuardBind
open P4
namespace GlideRV.Bridge.Glue.Flow.Guard
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {r : Bytes} {f : FP} {lib : Geo.ROM}

-- This is the actual CPU state at the read of x27+1248 or at the
-- rejection exit. No display procedure is evaluated to manufacture it.
structure Receipt (r : Bytes) (a t : State) (choice : Option Nat) : Prop where
  fixed : Geo.Fixed a t
  same : SameResult (view t) r
  flagByte : t.mem = flag a (if choice.isSome then 1 else 0)
  branch : match choice with
    | none => t.pc = 0x401039be
    | some k =>
      t.pc = readPC false ∧ regs t 20 = regs t 18+UInt32.ofNat k ∧ Place r k ∧ Displayed r t k

def Execution (p : Platform) (σ : Nat → W) (code : Code) (lib : Geo.ROM) (f : FP)
    (s t : State) (r : Bytes) : Prop :=
  ∃ a, Listed.Reached p σ code lib s a r ∧
    (match Listed.resultOffset r s with
     | none => Steps p σ code ⟨a,f⟩ ⟨t,f⟩ 2
     | some _ => Steps p σ code ⟨a,f⟩ ⟨t,report f (raw a)⟩
         (if visibleHeight (raw a) then 17 else 7)) ∧
    Receipt r a t (Geo.selectField r s)

theorem display (σ : Nat → W) (f : FP) (inst : Installed code)
    (layout : Layout p s) (cap : (sizeWord r).toNat ≤ 12)
    (reach : Listed.Reached p σ code lib s u r) :
    ∃ t, Execution p σ code lib f s t r := by
  have ready := reach
  obtain ⟨_,_,_,fixed,frame,same,exit⟩ := ready
  have map := layout.move fixed frame
  have eq : Geo.selectField r s =
      (Listed.resultOffset r s).filter (fun k => visibleHeight (load32 r (UInt32.ofNat k+12))) := rfl
  cases chosen : Listed.resultOffset r s with
  | none =>
    rw [chosen] at exit eq
    let t := {u with pc := 0x401039be,mem := flag u 0}
    have fix : Geo.Fixed u t := ⟨rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨t,u,reach,?_,?_⟩
    · rw [chosen]
      exact clear σ f inst exit map.byte
    · rw [eq];exact ⟨fix,preserved map same fix (x:=0) rfl,rfl,rfl⟩
  | some k =>
    rw [chosen,Listed.Exit] at exit
    have row := place cap chosen
    have ten := readable map.toAccess row exit.2
    obtain ⟨t,path,out⟩ := evaluate σ f inst exit.1 map.toAccess ten
    have copy := preserved map same out.stable out.stored
    have value := raw_word same row exit.2
    refine ⟨t,u,reach,?_,?_⟩
    · rw [chosen];exact path
    · rw [eq,chosen,Option.filter,←value]
      cases bit : visibleHeight (raw u)
      · rw [bit] at out
        exact ⟨out.stable,copy,out.stored,out.pc⟩
      · rw [bit] at out
        have ptr := out.pointer.trans exit.2
        rw [←out.stable.data] at ptr
        exact ⟨out.stable,copy,out.stored,out.pc,ptr,row,delivered copy out row exit.2⟩

end GlideRV.Bridge.Glue.Flow.Guard
