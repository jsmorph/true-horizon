import rv32.glide.SpanSafe
open P4
namespace GlideRV.Bridge.Glue.Flow.Span
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

variable {p : Platform} {σ : Nat → W} {code : Code} {lib : ROM} {s t u : State}

variable {e : Environment} {c : Calls} {m q : M} {n : Nat}

theorem append {a b d : M} (prefixRun : run p code e c n a = some b)
    (one : tick p code e c b = some d) : run p code e c (n+1) a = some d := by
  induction n generalizing a with
  | zero =>
    cases Option.some.inj prefixRun
    simp only [run,one,Option.bind_some]
  | succ k ih =>
    rw [run] at prefixRun ⊢
    cases step : tick p code e c a with
    | none => rw [step] at prefixRun;contradiction
    | some t =>
      rw [step] at prefixRun
      exact ih prefixRun

-- Induct over the topological order. Each tick consumes at least
-- one entry, even on a backwards jump in the physical image.
theorem finish (inst : Installed code) (map : Mapped p code e c m)
    (rows : Rows) (sub : ∀ row ∈ rows, row ∈ words) (ok : check rows = true)
    (room : n + rows.length ≤ words.length) (atPC : At rows q.cpu.pc)
    (prefixRun : run p code e c n m = some q)
    (track : Tracks q.cpu (expected q.cpu.pc)) (keep : Fixed e m.cpu q.cpu) :
    ∃ t k, k ≤ words.length ∧ run p code e c k m = some t ∧
      t.cpu.pc = stop ∧ Fixed e m.cpu t.cpu := by
  induction rows generalizing n q with
  | nil =>
    rcases atPC with eq|⟨w,mem⟩
    · exact ⟨q,n,room,prefixRun,eq,keep⟩
    · contradiction
  | cons row tail ih =>
    obtain ⟨pc,w⟩ := row
    have sub' : ∀ row ∈ tail, row ∈ words :=
      fun row mem => sub row (List.mem_cons_of_mem _ mem)
    rw [check] at ok
    cases dec : parse pc w with
    | none => rw [dec] at ok;contradiction
    | some i =>
      simp only [dec,Bool.and_eq_true,bne_iff_ne] at ok
      obtain ⟨⟨⟨ne,allow⟩,next⟩,rest⟩ := ok
      rw [List.length_cons] at room
      rcases atPC with eq|⟨v,mem⟩
      · exact ⟨q,n,by omega,prefixRun,eq,keep⟩
      rcases List.mem_cons.mp mem with hit|later
      · obtain ⟨pos,val⟩ := Prod.mk.inj hit
        subst pc v
        have load := inst _ _ (sub _ (List.mem_cons_self ..))
        have data := map n (by omega) q w i prefixRun ne load dec
        let t := execute e c q w i
        have step : tick p code e c q = some t := by
          simp [tick,load,dec,data,t,guard]
        have slot : Tracks t.cpu (after (expected q.cpu.pc) i) := tracked c track i
        have advance : At tail t.cpu.pc ∧ Tracks t.cpu (expected t.cpu.pc) :=
          transfer (reaches (s:=q.cpu) next) slot
        exact ih sub' rest (n:=n+1) (by omega) advance.1
          (append prefixRun step) advance.2 (keep.join (fixed w track allow))
      · exact ih sub' rest (by omega) (.inr ⟨v,later⟩) prefixRun track keep

theorem complete (inst : Installed code) (map : Mapped p code e c m)
    (beginAt : m.cpu.pc = start) :
    ∃ t k, k ≤ 153 ∧ run p code e c k m = some t ∧
      t.cpu.pc = stop ∧ Fixed e m.cpu t.cpu := by
  have first : At words m.cpu.pc := by
    rw [beginAt]
    obtain ⟨⟨pc,w⟩,head,eq⟩ := Option.map_eq_some_iff.mp linked.2.2.1
    change pc = start at eq
    subst pc
    exact .inr ⟨w,List.mem_of_mem_head? head⟩
  have track : Tracks m.cpu (expected m.cpu.pc) := by
    rw [beginAt, show expected start = none by decide +kernel]
    intro v h;contradiction
  rw [←linked.2.1]
  exact finish (q:=m) (n:=0) inst map words (fun _ h => h) linked.2.2.2
    (by simp) first rfl track ⟨fun _ _ => rfl,fun _ _ => rfl⟩

end GlideRV.Bridge.Glue.Flow.Span
