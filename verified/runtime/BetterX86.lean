import runtime.BetterObject
import DirectX86.DepthLimit
import DirectX86.ProgramCall
import DirectX86.ObjectProgram

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace LeanExe.X86.HorizonBetter
open Wasm Execution LeanExe.X86.Link LeanExe.X86.Native
open Native.Object.Info _root_.X86.Demo
open Horizon.Better

-- Charges for the two runtime helpers and the exported timer, in bytes.
def charges (index : Nat) := [112,160,480][index]?.getD 0

theorem graph : Depth.inspect source charges charges 128 = true := by decide +kernel

theorem entry_charge {im : Native.Image} (cost : Depth.costs source im charges = true) :
    charge source im 2 = 480 := by
  have h := List.all_eq_true.mp cost 2 (by decide +kernel)
  simpa [api.closed,charges] using h

-- The entry, actual loaded return values, and unchanged store are part of
-- the claim. The caller provides space for the arguments and execution.
def Computes (im : Native.Image) (c : Contents) : Prop :=
  functionIndex c.exports "betterDwell".toUTF8.data.toList = some 2 ∧
  ∀ p a d i s h : UInt64,
    let args : List Wasm.Value := [.i64 p,.i64 a,.i64 d,.i64 i,.i64 s,.i64 h]
    ∃ f y, c.functions[2]? = some f ∧ im.entries[2]? = some f.entry ∧
      y = Horizon.betterDwell p a d i s h ∧
      (a.toNat < 5000 → d.toNat < 2^32 → Horizon.DwellRule p a d i s h y) ∧
      ∀ {X : Setting} {site : Site} {x : Machine},
        Caller source im X site Host.empty () args x → 6 ≤ site.count →
        (480 ≤ site.budget.toNat → 480 ≤ site.stackBytes →
          ClosedRun X x (c.enter site f x) (Returned source im X site Host.empty
            (c.enter site f x) (initial source ()) 0 (LeanExe.Pipeline.Scalar.values y))) ∧
        (site.budget.toNat < 480 →
          ClosedRun X x (c.enter site f x) (Returned source im X site Host.empty
            (c.enter site f x) (initial source ()) 4 []))

theorem present : (⟨"betterDwell",2⟩ : Wasm.Export) ∈ source.exports := by
  decide +kernel

theorem sig : Execution.signature source 2 =
    some ⟨[.i64,.i64,.i64,.i64,.i64,.i64],[.i64,.i64,.i64]⟩ := by decide +kernel

theorem computes {im : Native.Image} {c : Contents} (program : Program source im c)
    (cost : Depth.costs source im charges = true) :
    Computes im c := by
  refine ⟨(program.lookup api.closed present).1, ?_⟩
  intro p a d i s h args
  obtain ⟨_,f,n,t,vs,row,entry,⟨rfl,result⟩,call,run⟩ :=
    program.verified (args := args) api.closed present sig
      ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
      (api.betterDwell.2.2 Host.empty.env (initial source ()) (p,a,d,i,s,h))
  have bound : n ≤ 480 := ((Depth.of_checks graph cost).peak_bounds
    (by decide +kernel) (by decide +kernel) call.1).2
  refine ⟨f,_,row,entry,rfl,Horizon.better_spec p a d i s h,?_⟩
  intro X site x caller space
  obtain ⟨success,short⟩ := run caller space
  rw [entry_charge cost] at short
  rw [result] at success
  exact ⟨fun budget stack => success (bound.trans budget) (bound.trans stack), short⟩

theorem execution :
    ∃ im pos data c, Native.compile source = .ok im ∧
      locate obj exe .code = some pos ∧ locate obj exe .info = some data ∧
      im.code.data.toList = exe.bytes pos (obj.length 1) ∧
      Object.Info.read.run (exe.bytes data (obj.length 2)) = .ok (c, []) ∧ Computes im c := by
  obtain ⟨im,pos,data,c,code,first,second,text,parsed,program⟩ :=
    Object.Info.executable Horizon.Better.compiled.validity artifact.roundTrip exact_object
      (by decide +kernel) kept
  have cost : Depth.costs source im charges = true := by
    cases Except.ok.inj (code.symm.trans image)
    simp only [Depth.costs, charge, Disk.text_word]
    decide +kernel
  exact ⟨im,pos,data,c,code,first,second,text,parsed,computes program cost⟩

#print axioms execution
open Lean in
run_cmd do
  for ax in ← collectAxioms ``execution do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "execution depends on {ax}"

end LeanExe.X86.HorizonBetter
