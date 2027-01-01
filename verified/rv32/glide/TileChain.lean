import rv32.glide.Trip
open P4
namespace GlideRV.Bridge
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000

-- The cache owns a single immutable view for one four-corner read. A
-- miss is represented by 65536. No return or peak value is assumed.
abbrev View := W → W → W → W
def corner (view : View) (z : Pair) := view (z.1 >>> 16) ((z.1 <<< 16) >>> 16) z.2

structure Lookup (p : Platform) (σ : Nat → W) (code : Code) (w : W) where
  entry : State
  program : Grid.Installed code
  atGrid : entry.pc = Grid.address
  ra : Address entry
  layout : Layout (Grid.context p σ code entry)
  domain : Grid.Domain (Grid.context p σ code entry).input
  view : View
  range : ∀ i j k, (view i j k).toNat ≤ 65536
  peakCode : Includes (fetch pc_peak app_peak) code
  read : ∀ t, run p σ code Grid.steps entry = some t →
    let packet := fun i => load32 t.mem ((Grid.context p σ code entry).slot i)
    let fetchAt := fun i => view (packet i) (packet (i+1)) (packet (i+2))
    if packet 5 = 4294967295 then w = 20000001
    else ∃ a : State, a.pc = pc_peak ∧ Address a ∧
      regs a 10 = fetchAt 6 ∧ regs a 11 = fetchAt 9 ∧
      regs a 12 = fetchAt 12 ∧ regs a 13 = fetchAt 15 ∧
      ∀ u, run p σ code (peak.length+1) a = some u → regs u 10 = w

variable {p : Platform} {σ : Nat → W} {code : Code} {w : W}

def RawPeak (q : Lookup p σ code w) {i} (r : Grid.Record i) (a : State) :=
  [regs a 10,regs a 11,regs a 12,regs a 13] =
    [corner q.view r.a,corner q.view r.b,corner q.view r.c,corner q.view r.d]

def KnownPeak (q : Lookup p σ code w) :=
  let c := Grid.context p σ code q.entry
  ∃ (r : Grid.Record c.input) (t a u : State),
    Grid.Returned c Grid.steps r t ∧ Grid.Locations r ∧ r.cell.1 ≠ 4294967295 ∧
    RawPeak q r a ∧ a.pc = pc_peak ∧ run p σ code (peak.length+1) a = some u ∧
    u.pc = a.x 1 ∧ Same a u ∧ regs u 10 = w ∧ 65536 ∉ codes (regs a) ∧
    PeakRule (regs a) (w,regs u 11) ∧
    ∀ x ∈ codes (regs a), (x/2*2-12956)*125000 ≤ (w.toNat-53600)*381

theorem tile_image (q : Lookup p σ code w) (known : w ≠ 20000001) : KnownPeak q := by
  obtain ⟨r,t,grid,whereAt⟩ := grid_image p σ code q.entry q.program q.atGrid q.ra q.layout q.domain
  have read := q.read t grid.ran
  dsimp only at read
  have saved (j : Nat) := congrArg (fun l : List W => l[j]?) grid.saved
  split at read
  · contradiction
  rename_i accepted
  have marker : load32 t.mem ((Grid.context p σ code q.entry).slot 5) = r.cell.1 :=
    Option.some.inj (saved 5)
  have valid : r.cell.1 ≠ 4294967295 := fun e => accepted (marker.trans e)
  obtain ⟨a,pc,ra,x,y,z,b,copy⟩ := read
  have w6 : load32 t.mem ((Grid.context p σ code q.entry).slot 6) =
      (Grid.updated _ r)[6]'(by exact of_decide_eq_true rfl) := Option.some.inj (saved 6)
  have w7 : load32 t.mem ((Grid.context p σ code q.entry).slot 7) =
      (Grid.updated _ r)[7]'(by exact of_decide_eq_true rfl) := Option.some.inj (saved 7)
  have w8 : load32 t.mem ((Grid.context p σ code q.entry).slot 8) =
      (Grid.updated _ r)[8]'(by exact of_decide_eq_true rfl) := Option.some.inj (saved 8)
  have w9 : load32 t.mem ((Grid.context p σ code q.entry).slot 9) =
      (Grid.updated _ r)[9]'(by exact of_decide_eq_true rfl) := Option.some.inj (saved 9)
  have w10 : load32 t.mem ((Grid.context p σ code q.entry).slot 10) =
      (Grid.updated _ r)[10]'(by exact of_decide_eq_true rfl) := Option.some.inj (saved 10)
  have w11 : load32 t.mem ((Grid.context p σ code q.entry).slot 11) =
      (Grid.updated _ r)[11]'(by exact of_decide_eq_true rfl) := Option.some.inj (saved 11)
  have w12 : load32 t.mem ((Grid.context p σ code q.entry).slot 12) =
      (Grid.updated _ r)[12]'(by exact of_decide_eq_true rfl) := Option.some.inj (saved 12)
  have w13 : load32 t.mem ((Grid.context p σ code q.entry).slot 13) =
      (Grid.updated _ r)[13]'(by exact of_decide_eq_true rfl) := Option.some.inj (saved 13)
  have w14 : load32 t.mem ((Grid.context p σ code q.entry).slot 14) =
      (Grid.updated _ r)[14]'(by exact of_decide_eq_true rfl) := Option.some.inj (saved 14)
  have w15 : load32 t.mem ((Grid.context p σ code q.entry).slot 15) =
      (Grid.updated _ r)[15]'(by exact of_decide_eq_true rfl) := Option.some.inj (saved 15)
  have w16 : load32 t.mem ((Grid.context p σ code q.entry).slot 16) =
      (Grid.updated _ r)[16]'(by exact of_decide_eq_true rfl) := Option.some.inj (saved 16)
  have w17 : load32 t.mem ((Grid.context p σ code q.entry).slot 17) =
      (Grid.updated _ r)[17]'(by exact of_decide_eq_true rfl) := Option.some.inj (saved 17)
  rw [w6,w7,w8] at x
  rw [w9,w10,w11] at y
  rw [w12,w13,w14] at z
  rw [w15,w16,w17] at b
  obtain ⟨u,ran,ret,same,spec⟩ := peak_file.2.2.2 p σ code a q.peakCode pc ra
  have call : Called pc_peak app_peak peak (regs a) (w,regs u 11) :=
    ⟨p,σ,code,a,u,q.peakCode,pc,ra,rfl,ran,by rw [copy u ran]⟩
  have ok : ∀ v ∈ codes (regs a), v ≤ 65536 := by
    simp only [codes,List.forall_mem_cons,x,y,z,b]
    exact ⟨q.range _ _ _,q.range _ _ _,q.range _ _ _,q.range _ _ _,by simp⟩
  obtain ⟨gap,dominates⟩ := peak_image call ok
  rw [copy u ran] at spec
  refine ⟨r,t,a,u,grid,whereAt,valid,?_,pc,ran,ret,same,copy u ran,
    fun m => known (gap.mpr (.inl m)),spec,dominates known⟩
  unfold RawPeak
  rw [x,y,z,b]
  rfl

-- An occurrence owns its read, even if another position has identical height.
abbrev Reads (j : Trip p σ code) :=
  (i : Fin j.heights.length) → Lookup p σ code (j.heights.get i)

theorem reachable_tiles {j : Trip p σ code} {route} (h : Derived j route)
    (reachable : 2000000000 ≤ route.out.1.toNat)
    (reads : Reads j) : ∀ i, KnownPeak (reads i) := by
  intro i
  apply tile_image
  intro gap
  have miss : 20000001 ∈ route.xs := by
    rw [h.samples,←gap]
    exact List.get_mem _ _
  have bad := gap_image route.planner route.scanCall route.domain miss
  rw [bad] at reachable
  contradiction
end GlideRV.Bridge
