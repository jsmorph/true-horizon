import rv32.Linked
import rv32.Words

open LeanExe.RV32
namespace Dwell
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

-- The four linker destinations are the C++ labels in the alert handler.
def destination (event : UInt32) : UInt32 :=
  if event = 0 then p53 else if event = 1 then p54 else if event = 2 then p55 else p56

def read (m : Mem) (off : UInt32) := load32 m (B + off)
def put (m : Mem) (off v : UInt32) := store32 m (B + off) v
def candidate (m : Mem) := key (read m 0)
def elapsed (m : Mem) := read m 4 - read m 12
def total (m : Mem) := elapsed m + read m 20

def tick (m : Mem) := put m 12 (read m 4)
def reset (m : Mem) (id : UInt32) := put (put m 16 id) 20 0
def mark (m : Mem) (id : UInt32) :=
  store32 m (cell B id) (load32 m (cell B id) ||| mask id)
def recorded (m : Mem) (id : UInt32) := reset (mark m id) 0
def notify (m : Mem) := recorded (put m 8 3) (candidate m)

-- This is a description of the register paths, not the behavioral specification.
def body (m : Mem) : Mem :=
  let id := candidate m
  if id = 0 then reset m 0
  else if load32 m (cell B id) &&& mask id ≠ 0 then reset m 0
  else if read m 8 = 2 then recorded m id
  else if read m 16 ≠ id then reset m id
  else if total m < read m 20 then notify m
  else if 5000 ≤ total m then notify m
  else put m 20 (total m)

theorem fits : Fits B := by unfold Fits; decide +kernel
theorem valid (c : Context) (h : c.base = B) (id : UInt32) (hi : id.toNat < 65536) :
    Slot c.base (cell B id) := by rw [h]; exact inside fits hi

def Exit (c : Context) (m : Mem) (t : State) : Prop :=
  ∃ a b d, t = snap c (destination (read m 8)) a b d m

variable {c : Context} {a b d : UInt32} {m : Mem}

theorem stop {pc : UInt32} (h : destination (read m 8) = pc) : K c (Exit c m) pc a b d m :=
  ⟨0, _, rfl, a, b, d, by rw [h]⟩

theorem dispatch (hb : c.base = B) : K c (Exit c (tick m)) p44 a b d m := by
  apply i44 hb
  apply i45 hb
  apply i46 hb
  by_cases h0 : read (tick m) 8 = 0
  · apply i47yes h0
    apply stop
    simp [destination, h0]
  apply i47no h0
  apply i48
  by_cases h1 : read (tick m) 8 = 1
  · apply i49yes h1
    apply stop
    simp [destination, h1]
  apply i49no h1
  apply i50
  by_cases h2 : read (tick m) 8 = 2
  · apply i51yes h2
    apply stop
    simp [destination, h2]
  apply i51no h2
  apply i52
  apply stop
  simp [destination, h0, h1, h2]

theorem cleared (hb : c.base = B) : K c (Exit c (tick (reset m 0))) p42 a b d m := by
  apply i42 hb
  apply i43 hb
  exact dispatch hb

theorem record (hb : c.base = B) (hi : b.toNat < 65536) :
    K c (Exit c (tick (recorded m b))) p34 a b d m := by
  have hs := valid c hb b hi
  apply i34
  apply i35
  apply i36 hb
  apply i37
  apply i38
  apply i39 hs
  apply i40
  apply i41 hs
  exact cleared hb

theorem report (hb : c.base = B) : K c (Exit c (tick (notify m))) p32 a (candidate m) d m := by
  apply i32
  apply i33 hb
  exact record hb (key_bound _)

theorem paths (hb : c.base = B) : K c (Exit c (tick (body m))) p0 a b d m := by
  have hi : (candidate m).toNat < 65536 := key_bound _
  apply i0 hb
  apply i1
  apply i2
  apply i3
  unfold body
  dsimp only
  split
  · rename_i h
    apply i4yes h
    exact cleared hb
  rename_i h
  apply i4no h
  apply i5
  apply i6
  apply i7 hb
  apply i8 (valid c hb _ hi)
  apply i9
  apply i10
  apply i11
  split
  · rename_i h
    apply i12yes h
    exact cleared hb
  rename_i unseen
  apply i12no unseen
  apply i13 hb
  apply i14
  split
  · rename_i h
    apply i15yes h
    exact record hb hi
  rename_i other
  apply i15no other
  apply i16 hb
  split
  · rename_i h
    apply i17yes h
    apply i29 hb
    apply i30 hb
    apply i31
    exact dispatch hb
  rename_i same
  apply i17no same
  apply i18 hb
  apply i19 hb
  apply i20
  apply i21 hb
  apply i22
  split
  · rename_i h
    apply i23yes h
    exact report hb
  rename_i nowrap
  apply i23no nowrap
  apply i24
  apply i25
  split
  · rename_i h
    apply i26yes h
    exact report hb
  rename_i early
  apply i26no early
  apply i27 hb
  apply i28
  exact dispatch hb

end Dwell
