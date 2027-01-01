import rv32.glide.Payload
open P4 GlideRV.Channel
namespace GlideRV.Bridge.Glue
set_option maxHeartbeats 2700000
set_option maxRecDepth 8100

variable {p : Platform} {σ : Nat → W} {code : Code} {s : State}

structure Pending (m : Bytes) (b : Box Bytes) : Prop where
  token : load32 m middle = Channel.token b
  apart : Isolated m
  data : Resident m b.middle (b.data b.middle)

-- The input equation concerns only a finished worker slot in memory
-- before the post. Recover Pending from the actual instruction path.
theorem post_payload (b : Box Bytes) (ok : Safe b) (x : Bytes) (worker : Bool)
    (h : Producer p code s worker)
    (l : Layout (mailbox p σ code (entered (postSite worker) s)))
    (owner : regs s 11 = b.back) (old : load32 s.mem middle = token b)
    (apart : Isolated s.mem) (source : Resident s.mem b.back x) :
    Safe (sent b x) ∧ ∃ u, Path p σ code s u ∧
      u.pc = (postSite worker).pc + (if worker then 16 else 8) ∧
      load32 u.mem array = load32 s.mem array ∧ load32 u.mem front = load32 s.mem front ∧
      load32 u.mem back = (sent b x).back ∧
      Pending u.mem (sent b x) ∧ ∀ off : W, off.toNat < 960 →
        u.mem (slot (load32 u.mem array) b.front + off) =
        s.mem (slot (load32 s.mem array) b.front + off) := by
  obtain ⟨safe,_,payload,u,path,stop,owner',tag,keep⟩ := producer_image b x ok worker h l owner old
  have pool : load32 u.mem array = load32 s.mem array := by
    rw [load32,load32,keep _ (by decide) (by decide),keep _ (by decide) (by decide),
      keep _ (by decide) (by decide),keep _ (by decide) (by decide)]
  have stable (i : W) (hi : i.toNat < 3) (j : W) (hj : j.toNat < 960) :
      u.mem (slot (load32 u.mem array) i + j) = s.mem (slot (load32 s.mem array) i + j) := by
    rw [pool];exact keep _ (apart i hi j hj).1 (apart i hi j hj).2.2.2
  have index : load32 u.mem front = load32 s.mem front := by
    rw [load32,load32,keep _ (by decide) (by decide),keep _ (by decide) (by decide),
      keep _ (by decide) (by decide),keep _ (by decide) (by decide)]
  refine ⟨safe,u,path,stop,pool,index,owner',⟨tag,?_,?_⟩,stable b.front ok.consumer⟩
  · unfold Isolated
    rw [pool]
    exact apart
  · intro j hj
    rw [stable _ safe.pending j hj,payload]
    exact source j hj

-- A returned reader pointer with exactly the last completed payload.
structure Held (m : Bytes) (b : Box Bytes) (r : Bytes) : Prop where
  safe : Safe b
  front : load32 m Glue.front = b.front
  token : load32 m middle = Channel.token b
  data : ∀ j : W, j.toNat < 960 → m (load32 m current + j) = r j

theorem exchange_image (σ : Nat → W) (b : Box Bytes) (safe : Safe b) (fresh : b.fresh = true)
    (h : Consumer p code) (pc : s.pc = Reader.site.pc-8) (global : regs s 3 = gp)
    (owner : load32 s.mem front = b.front) (old : load32 s.mem middle = token b) :
    ∃ u, Path p σ code s u ∧ u.pc = Take.pc+12 ∧ u.mem = s.mem ∧
    ∀ (xs : List Bytes) (m : Bytes), Pending m (posts b xs) →
      ∃ v, Path p σ code {u with mem := m} v ∧ v.pc = Reader.site.pc+42 ∧
        load32 v.mem array = load32 m array ∧ load32 v.mem back = load32 m back ∧
        load32 v.mem current = slot (load32 m array) (taken (posts b xs)).front ∧
        Held v.mem (taken (posts b xs)) (xs.getLast?.getD (b.data b.middle)) := by
  obtain ⟨u,start,atPC,clean,resume⟩ := receive_image σ b safe fresh h pc global owner old
  refine ⟨u,start,atPC,clean,?_⟩
  intro xs m pending
  obtain ⟨ok,v,path,done,front,addr,tag,ptr,idx,data⟩ := resume xs m pending.token pending.apart pending.data
  exact ⟨v,path,done,ptr,idx,addr,ok,front,tag,data⟩

-- This is the remaining reader interval. The scheduler may change other
-- memory. No post may write the held slot until the next take.
structure Retains (m : Bytes) (c : Context) : Prop where
  keep : ∀ i : W, i.toNat < 960 →
    c.entry.mem (load32 m current+i) = m (load32 m current+i)
  normal : ∀ i : Nat, i % 4 = 0 → i+4 ≤ 960 →
    let a := load32 m current + UInt32.ofNat i
    Stream.Readable c.p a ∧ ∀ k : W, k < 4 → ∀ j, j < c.size → ¬a+k-c.slot j < 4

theorem Held.snapshot {m b r c} (h : Held m b r) (e : Retains m c) :
    Snapshot c (load32 m current) r :=
  ⟨fun i hi => (e.keep i hi).trans (h.data i hi),e.normal⟩

theorem Held.packet {m b r c} (h : Held m b r) (e : Retains m c)
    (ptr : regs c.entry 11 = load32 m current + 412) :
    Fill.Published c (sizeWord r) (fields r) := (h.snapshot e).published ptr
end GlideRV.Bridge.Glue
