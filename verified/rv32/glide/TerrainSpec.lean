import rv32.glide.ScanBridge
import rv32.glide.Coverage
open P4
namespace GlideRV.Bridge

theorem counted {p σ code n k s t} (ran : run p σ code n s = some t) (h : n = k) :
    run p σ code k s = some t := h ▸ ran

structure Completed (c : Context) (n : Nat) (packet : List W) (t : State) : Prop where
  ran : run c.p c.σ c.code n c.entry = some t
  pc : t.pc = c.entry.x 1
  stack : regs t 2 = regs c.entry 2
  preserved : ∀ j, j < 32 → caller j = false → regs t j = regs c.entry j
  saved : (List.range packet.length).map (fun i => load32 t.mem (c.slot i)) = packet
  outside : ∀ b : W, (∀ i, i < c.size → ¬ b-c.slot i < 4) → t.mem b = c.entry.mem b
  trace : t.trace = c.entry.trace
  reads : t.reads = c.entry.reads

namespace Grid

def context (p : Platform) (σ : Nat → W) (code : Code) (s : State) : Context :=
  ⟨p,σ,code,s,10,18,4⟩

structure Record (i : Regs) where
  row : Pair
  col : Pair
  cell : Pair
  a : Pair
  b : Pair
  c : Pair
  d : Pair
  rowCall : On pc_quant app_quant quant [i 2,1,65536] row
  colCall : On pc_quant app_quant quant [i 3,1,65536] col
  cellCall : On pc_cell app_cell GlideRV.cell [i 0,i 1,row.1,col.1,i 4] cell
  aCall : On pc_vertex app_vertex vertex [cell.1,cell.2,i 4,0] a
  bCall : On pc_vertex app_vertex vertex [cell.1,cell.2,i 4,1] b
  cCall : On pc_vertex app_vertex vertex [cell.1,cell.2,i 4,2] c
  dCall : On pc_vertex app_vertex vertex [cell.1,cell.2,i 4,3] d

def triple (z : Pair) := [z.1 >>> 16,(z.1 <<< 16) >>> 16,z.2]
def updated (i : Regs) (r : Record i) := [i 0,i 1,i 2,i 3,i 4,r.cell.1] ++
  triple r.a ++ triple r.b ++ triple r.c ++ triple r.d

def Returned (c : Context) (n : Nat) (r : Record c.input) := Completed c n (updated c.input r)

end Grid

namespace Ray
def context (p : Platform) (σ : Nat → W) (code : Code) (s : State) : Context :=
  ⟨p,σ,code,s,10,6,4⟩

-- The acquired array extends to the altitude floor or 80 NM. The
-- controller independently recomputes the cutoff before reading it.
structure Extent (c : Context) (xs : List W) : Prop extends Samples c xs where
  valid : (c.input 0).toNat ≤ 20000000
  endAt : ∀ d : Nat, 0 < d → (d < (c.input 4).toNat ↔ d < 80000 ∧
    d*(c.input 1).toNat + 65136000 ≤ 10*(c.input 0).toNat)

theorem Extent.computed {c xs limit} (s : Extent c xs)
    (cut : On pc_horizonEnd app_horizonEnd horizonEnd [c.input 0,c.input 1] limit) :
    limit.1 = c.input 4 := by
  obtain ⟨x,call,args⟩ := cut
  simp at args
  have spec := post horizonEnd_file.2.2 call
  simp only [HorizonEndRule,args] at spec
  obtain ⟨pos,h⟩ := spec s.valid s.rate
  apply UInt32.toNat_inj.mp
  have a := (h _ s.stop).trans (s.endAt _ s.stop).symm
  have b := (h _ pos).trans (s.endAt _ pos).symm
  omega

theorem Extent.planned {c xs limit n} (s : Extent c xs)
    (cut : On pc_horizonEnd app_horizonEnd horizonEnd [c.input 0,c.input 1] limit)
    (p : On pc_plan app_plan plan [limit.1,c.input 3,c.input 1] n) :
    n.1.toNat = xs.length := by
  rw [s.computed cut] at p
  exact s.count p

structure Record (i : Regs) (xs : List W) where
  limit : Pair
  count : Pair
  reach : Pair
  cut : On pc_horizonEnd app_horizonEnd horizonEnd [i 0,i 1] limit
  planCall : On pc_plan app_plan plan [limit.1,i 3,i 1] count
  scanCall : Scanned true [i 0,i 1,i 2,i 3,0,0,count.1] xs reach

def Returned (c : Context) (n : Nat) {xs} (r : Record c.input xs) :=
  let i := c.input
  Completed c n [i 0,i 1,i 2,i 3,i 4,r.reach.1]

end Ray

namespace Field
def context (p : Platform) (σ : Nat → W) (code : Code) (s : State) : Context :=
  ⟨p,σ,code,s,10,9,4⟩

structure Record (i : Regs) (xs : List W) where
  arrival : Pair
  count : Pair
  margin : Pair
  pointCall : On pc_point app_point point [i 0,i 1,i 5,i 6,i 2,1,1] arrival
  planCall : On pc_plan app_plan plan [i 4,i 3,i 1] count
  scanCall : Scanned false [i 0,i 1,i 2,i 3,arrival.1,0,count.1] xs margin

def Returned (c : Context) (n : Nat) {xs} (r : Record c.input xs) :=
  let i := c.input
  Completed c n [i 0,i 1,i 2,i 3,i 4,i 5,i 6,r.margin.1,r.margin.2]
end Field
end GlideRV.Bridge
