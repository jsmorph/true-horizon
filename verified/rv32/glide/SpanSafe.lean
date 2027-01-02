import rv32.glide.SpanRegs
open P4
namespace GlideRV.Bridge.Glue.Flow.Span
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {m : M} {e : Environment} {c : Calls} {i : Action} {a : Option W}

-- Reuse the byte-separation lemma with the actual store operand.
theorem quiet (h : Tracks s a) (ok : permitted a i = true) (x : W)
    (sep : Protected e (s.x 27) (s.x 2) x) : memory e s i x = s.mem x := by
  cases i with
  | call dest => exact change_keep sep (.external dest) ok _ _
  | put v b k n =>
    let actual := {e with value := fun _ _ => s.x v}
    have safe : Protected actual (s.x 27) (s.x 2) x :=
      ⟨⟨sep.privateMem,sep.stats,sep.localSlot,sep.outSlot⟩,sep.history,sep.display⟩
    simp only [permitted,beq_iff_eq] at ok
    split at ok
    · rename_i eq
      subst b
      exact change_keep safe (.panel k n) ok 0 s.mem
    split at ok
    · rename_i eq
      subst b
      exact change_keep safe (.stack k n) ok 0 s.mem
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨eq,pred⟩,allowed⟩ := ok
    subst b
    rw [memory,h _ pred]
    exact change_keep safe (.stats k n) allowed 0 s.mem
  | _ => rfl

structure Fixed (e : Environment) (s t : State) : Prop where
  live : ∀ r : R, dead r.val = false → t.x r = s.x r
  bytes : ∀ x, Protected e (s.x 27) (s.x 2) x → t.mem x = s.mem x

theorem Fixed.join (f : Fixed e s t) (g : Fixed e t u) : Fixed e s u := by
  refine ⟨fun r h => (g.live r h).trans (f.live r h),fun x sep => ?_⟩
  rw [g.bytes x (by rw [f.live 27 (by decide),f.live 2 (by decide)];exact sep)]
  exact f.bytes x sep

theorem fixed (w : W) (h : Tracks m.cpu a) (ok : permitted a i = true) :
    Fixed e m.cpu (execute e c m w i).cpu :=
  ⟨registers c m ok,quiet h ok⟩

def At (rows : Rows) (pc : W) := pc = stop ∨ ∃ w, (pc,w) ∈ rows

theorem transfer {rows : Rows} {d : W} (ok : edgeOK rows a d = true)
    (h : Tracks s a) : At rows d ∧ Tracks s (expected d) := by
  simp only [edgeOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at ok
  constructor
  · rcases ok.1 with eq|⟨⟨pc,w⟩,mem,eq⟩
    · exact .inl eq
    · change pc = d at eq
      subst pc
      exact .inr ⟨w,mem⟩
  · rcases ok.2 with eq|eq
    · rw [eq];intro v hv;contradiction
    · rw [eq];exact h

theorem reaches {rows : Rows} {w : W}
    (next : successors rows a (s.pc+width w) i = true) :
    edgeOK rows a (target s w i) = true := by
  cases i with
  | branch mode r b dest =>
    rw [successors,Bool.and_eq_true] at next
    rw [target]
    split
    · exact next.2
    · exact next.1
  | _ => exact next

end GlideRV.Bridge.Glue.Flow.Span
