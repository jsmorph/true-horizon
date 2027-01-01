import rv32.glide.TerrainSpec
namespace GlideRV.Bridge.Grid
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

structure Domain (i : Regs) : Prop where
  width : 0 < (i 4).toNat
  limit : (i 4).toNat ≤ 1296000
  row : (i 0).toNat ≤ (i 4).toNat/2
  col : (i 1).toNat ≤ (i 4).toNat
  dr : GridInput (i 2)
  dc : GridInput (i 3)

def Coordinates (row col : Nat) (z : Pair) :=
  (z.1 >>> 16).toNat = row/256 ∧ ((z.1 <<< 16) >>> 16).toNat = col/256 ∧
  z.2.toNat = row%256*256+col%256 ∧ z.2.toNat < 65536

def AtCorner (row col w : Nat) (k : W) (z : Pair) :=
  Coordinates (row+k.toNat/2) ((col+k.toNat%2)%w) z

def Locations {i : Regs} (r : Record i) :=
  let w := (i 4).toNat
  let u := (i 0).toNat+r.row.1.toNat
  let v := (i 1).toNat+r.col.1.toNat
  let a := u-65536
  let b := r.cell.2.toNat
  Down (gridDen (i 2)) r.row.1.toNat (gridNum (i 2)) ∧
  Down (gridDen (i 3)) r.col.1.toNat (gridNum (i 3)) ∧
  b < w ∧ (b+65536)%w = v%w ∧
  (if 65536 ≤ u ∧ u < 65536+w/2 then
     r.cell.1.toNat = a ∧ a+1 ≤ w/2 ∧ AtCorner a b w 0 r.a ∧ AtCorner a b w 1 r.b ∧
       AtCorner a b w 2 r.c ∧ AtCorner a b w 3 r.d
   else r.cell.1.toNat = 4294967295)

private theorem unpack {z : Pair} {row col : Nat} (hw : col < 1296000)
    (h : z.1.toNat = row/256*65536+col/256) (u : z.2.toNat = row%256*256+col%256)
    (v : z.2.toNat < 65536) : Coordinates row col z := by
  simp only [Coordinates,UInt32.toNat_shiftRight,UInt32.toNat_shiftLeft,
    UInt32.reduceToNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.reduceMod,Nat.reducePow]
  omega

theorem locations {i : Regs} (r : Record i) (d : Domain i) : Locations r := by
  obtain ⟨dr,hr⟩ := grid_image r.rowCall d.dr
  obtain ⟨dc,hc⟩ := grid_image r.colCall d.dc
  obtain ⟨x,call,args⟩ := r.cellCall
  simp at args
  have eq := post cell_file.2.2 call
  simp only [CellRule,args] at eq
  obtain ⟨row,col,wrap⟩ := eq d.width d.limit d.row d.col hr hc
  refine ⟨dr,dc,col,wrap,?_⟩
  split
  · rename_i ok
    rw [ite_eq_left ok] at row
    have vertexAt (k : W) (hk : k.toNat < 4) (z : Pair)
        (h : On pc_vertex app_vertex vertex [r.cell.1,r.cell.2,i 4,k] z) :
        Coordinates ((i 0).toNat+r.row.1.toNat-65536+k.toNat/2)
          ((r.cell.2.toNat+k.toNat%2)%(i 4).toNat) z := by
      obtain ⟨a,c,hs⟩ := h
      simp at hs
      have e := post vertex_file.2.2 c
      simp only [VertexRule,hs,row] at e
      obtain ⟨l,u,v⟩ := e d.width d.limit (by omega) col hk
      exact unpack (Nat.lt_of_lt_of_le (Nat.mod_lt _ d.width) d.limit) l u v
    exact ⟨row,by omega,vertexAt 0 (by decide) _ r.aCall,vertexAt 1 (by decide) _ r.bCall,
      vertexAt 2 (by decide) _ r.cCall,vertexAt 3 (by decide) _ r.dCall⟩
  · rename_i bad
    exact (row.trans (ite_eq_right bad))
end GlideRV.Bridge.Grid
