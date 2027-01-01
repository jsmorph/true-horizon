import rv32.glide.Frame
open P4
namespace GlideRV.Bridge.Glue.Flow
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

variable {p : Platform} {σ : Nat → W} {code : Code}

def copyEnd (f : Bool) : W := if f then 0x401056cc else 0x40105b4c

-- No setting of the score or of the copy entry's PC, stack, memory
-- or result pointer by the caller. Only the normal ABI, stack layout
-- and ordinary readable/writable memory are required at those points.
structure Caller (j : Trip p σ code) (f : Bool) (dest : W) (rom : Bytes)
    (v : Values) (rest : State) : Prop where
  site : ∃ s : State, s.pc = site_1074810302.pc ∧ here site_1074810302 code ∧
    j.terrain = entered site_1074810302 s
  packet : regs j.terrain 10 = regs j.terrain 2+76
  pointer : regs j.terrain 9 = row (regs j.terrain 2) f+12
  installed : if f then Work.Listed.Loaded code else Work.Destination.Loaded code
  saved : Saved (regs j.terrain 2) f dest j.terrain.mem
  library : ∀ u, run p σ code (Field.steps j.heights.length) j.terrain = some u →
    load32 u.mem (regs u 2+104) ≠ 0 → RomFrame (regs j.terrain 2) u.mem rom
  stack : ∀ u m, run p σ code (Field.steps j.heights.length) j.terrain = some u →
    Score.project u rom = some (0x40104bce,m) →
    Work.Ranges p (finish rest (regs j.terrain 2+368) dest (returnPC f)
      (finalMemory (regs j.terrain 2) f m v)) f

-- The numerical source, projected paths, actual copy and any subsequent
-- post of that same record are tied to one returned memory.
theorem through_copy (j : Trip p σ code) (f : Bool) (dest : W) (rom : Bytes)
    (v : Values) (rest : State) (h : Caller j f dest rom v rest) :
    ∃ (route : Profile) (a u : State) (m : Bytes) (s t : State), Derived j route ∧ a.pc = site_1074810302.pc ∧
      step p σ code a = some j.terrain ∧
      run p σ code (Field.steps j.heights.length) j.terrain = some u ∧
      Score.project u rom = some (0x40104bce,m) ∧
      execute (regs j.terrain 2) (regs j.terrain 9) m v rest = some s ∧
      regs s 8 = dest ∧ Work.Ranges p s f ∧ Work.Stored p σ code s t f (copyEnd f) ∧
      load32 t.mem (Work.dst s f 6) = route.out.1 ∧
      load32 t.mem (Work.dst s f 7) = v.seconds ∧
      ∀ r, Work.Remains s t f r →
        j.score = some (if f then (field (Work.capture r) (Work.count s).toNat).score
                          else load32 (Work.capture r) (920+24)) := by
  obtain ⟨a,pc,link,entry⟩ := h.site
  obtain ⟨call,_,ra,_⟩ := transfer site_1074810302_good p σ code a pc link
  rw [←entry] at call ra
  obtain ⟨route,u,m,derived,ran,store,score⟩ := Score.trip_store j ra h.packet rom
  let sp := regs j.terrain 2
  have frame := field_frame h.packet h.pointer ra h.saved ran store (h.library u ran)
  let s := finish rest (sp+368) dest (returnPC f) (finalMemory sp f m v)
  obtain ⟨flow,address,atPC,_,exactScore⟩ := returned sp dest f m v rest frame
  have layout := h.stack u m ran store
  have copied : ∃ t, Work.Stored p σ code s t f (copyEnd f) := by
    have loaded := h.installed
    cases f with
    | true => exact Work.Listed.copy_image σ loaded atPC layout
    | false => exact Work.Destination.copy_image σ loaded atPC layout
  obtain ⟨t,path⟩ := copied
  rw [h.pointer,UInt32.add_assoc] at score
  have word : Work.word s f 6 = route.out.1 := exactScore.trans score
  refine ⟨route,a,u,m,s,t,derived,pc,call,ran,store,?_,address,layout,path,
    ((path.result layout).2.1 6 (by decide)).trans word,?_,?_⟩
  · rw [h.pointer];exact flow
  · have loc : Work.src s f 7 = row sp f+28 := by
      change sp+368+UInt32.ofNat ((if f then 168 else 112)+4*7) = _
      cases f <;> rw [row,UInt32.add_assoc (sp+368)] <;> rfl
    rw [(path.result layout).2.1 7 (by decide),Work.word,loc]
    exact Dwell.load_same _ _ _
  · intro r kept
    rw [derived.result,←word]
    cases f
    · rw [Work.destination layout path kept];rfl
    · rw [Work.listed layout path kept];rfl
end GlideRV.Bridge.Glue.Flow
