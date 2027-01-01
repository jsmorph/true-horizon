import rv32.glide.Ports
open P4
namespace GlideRV.Bridge.Target
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

def context (p : Platform) (σ : Nat → W) (code : Code) (s : State) : Context :=
  ⟨p,σ,code,s,10,13,0⟩

def valid (score seconds : W) : Prop :=
  1800000125 ≤ score.toNat ∧ score.toNat ≤ 2400000000 ∧ seconds.toNat ≤ 240
instance (s d : W) : Decidable (valid s d) := by unfold valid;infer_instance

def mask (score seconds : W) :=
  bit (score - 1800000125) 599999876 &&& bit seconds 241

theorem check (s d : W) : mask s d = if valid s d then 1 else 0 := by
  have a : s - 1800000125 < 599999876 ↔
      1800000125 ≤ s.toNat ∧ s.toNat ≤ 2400000000 := by
    have h := s.toNat_lt
    simp only [UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,UInt32.reduceToNat]; omega
  have b : d < 241 ↔ d.toNat ≤ 240 := by
    simp only [UInt32.lt_iff_toNat_lt,UInt32.reduceToNat];omega
  simp only [mask,bit,a,b,valid]
  split <;> split <;> simp_all <;> try omega

def resulting (i : Regs) (score seconds : W) :=
  let q := if valid score seconds then (1 : W) else 0
  save (save i 1 (score*q)) 4 (seconds*q)

theorem target_image (p : Platform) (σ : Nat → W) (code : Code) (s : State) (score : W)
    (inc : Installed code) (entry : s.pc = pc) (ra : Address s)
    (l : Layout (context p σ code s)) (src : Source (context p σ code s) (regs s 11+24) score) :
    let c := context p σ code s
    ∃ t, run p σ code 15 s = some t ∧ t.pc = s.x 1 ∧
      regs t 10 = (if valid score (regs s 12) then 1 else 0) ∧
      Memory c (resulting c.input score (regs s 12)) t ∧
      ∀ j, j < 32 → caller j = false → regs t j = regs s j := by
  let c := context p σ code s
  let sec := regs s 12
  have h := start (c := c) entry
  have a := h.source 5 11 24 (regs s 11) score (d0 inc) (by decide) rfl src
  have b := a.alu .lui 6 0 0 439453 0 0 (d1 inc) (by decide) rfl rfl
  have d := b.alu .addi 6 6 0 637 1799999488 0 (d2 inc) (by decide) rfl rfl
  have e := d.alu .sub 6 5 6 0 score 1800000125 (d3 inc) (by decide) rfl rfl
  have f := e.alu .lui 7 0 0 146484 0 0 (d4 inc) (by decide) rfl rfl
  have g := f.alu .addi 7 7 0 1412 599998464 0 (d5 inc) (by decide) rfl rfl
  have i := g.alu .sltu 6 6 7 0 (score-1800000125) 599999876 (d6 inc) (by decide) rfl rfl
  have j := i.alu .sltiu 7 12 0 241 sec 0 (d7 inc) (by decide) rfl rfl
  have k := j.alu .band 6 6 7 0 (bit (score-1800000125) 599999876) (bit sec 241)
    (d8 inc) (by decide) rfl rfl
  have m := k.alu .mul 5 5 6 0 score (mask score sec) (d9 inc) (by decide) rfl rfl
  have o := m.alu .mul 12 12 6 0 sec (mask score sec) (d10 inc) (by decide) rfl rfl
  have q := o.write l 10 5 4 1 (regs s 10) (score*mask score sec) (d11 inc)
    (by exact of_decide_eq_true rfl) rfl rfl rfl
  have r := q.write l 10 12 16 4 (regs s 10) (sec*mask score sec) (d12 inc)
    (by exact of_decide_eq_true rfl) rfl rfl rfl
  have v := r.alu .addi 10 6 0 0 (mask score sec) 0 (d13 inc) (by decide) rfl rfl
  obtain ⟨t,ran,ret,fits,mem⟩ := v.finish ra (d14 inc) rfl
  have val := fits 10 (by decide) (mask score sec) rfl
  rw [check] at mem val
  refine ⟨t,ran,ret,val,mem,?_⟩
  intro x hx ok
  apply fits _ hx
  simp [caller] at ok
  simp only [put,ite_eq_right (show x ≠ 10 by omega),ite_eq_right (show x ≠ 12 by omega),
    ite_eq_right (show x ≠ 5 by omega),ite_eq_right (show x ≠ 6 by omega),
    ite_eq_right (show x ≠ 7 by omega)]
  rfl
end GlideRV.Bridge.Target
