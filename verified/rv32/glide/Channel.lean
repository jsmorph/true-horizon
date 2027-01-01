import rv32.glide.Run
namespace GlideRV.Channel

-- The payload can be an entire byte image. The private buffer need not
-- equal any earlier result. Only a completed sweep makes it observable.
structure Box (α : Type) where
  data : W → α
  back : W
  front : W
  middle : W
  fresh : Bool

variable {α : Type} (b : Box α)
def token := if b.fresh then b.middle ||| 4 else b.middle

def init (data : W → α) : Box α := ⟨data,0,1,2,false⟩

structure Safe (b : Box α) : Prop where
  producer : b.back.toNat < 3
  consumer : b.front.toNat < 3
  pending : b.middle.toNat < 3
  exclusive : b.front ≠ b.back
  separate : b.middle ≠ b.back
  reserved : b.middle ≠ b.front

def sent (x : α) : Box α :=
  ⟨fun i => if i = b.back then x else b.data i, b.middle,b.front,b.back,true⟩

def taken : Box α := ⟨b.data,b.back,b.middle,b.front,false⟩

theorem bits (i : W) (h : i.toNat < 3) :
    i &&& 4 = 0 ∧ i &&& 3 = i ∧ (i ||| 4) &&& 3 = i ∧ (i ||| 4) &&& 4 = 4 ∧ i ||| 4 ≠ 0 := by
  have t : i = 0 ∨ i = 1 ∨ i = 2 := by simp only [← UInt32.toNat_inj,UInt32.reduceToNat];omega
  rcases t with rfl|rfl|rfl <;> decide

theorem token_rule (s : Safe b) :
    token b &&& 3 = b.middle ∧ (token b &&& 4 ≠ 0 ↔ b.fresh = true) := by
  obtain ⟨a,h,k,l,_⟩ := bits _ s.pending
  unfold token
  cases b.fresh <;> simp [a,h,k,l]

theorem publish_rule (s : Safe b) (x : α) :
    Safe (sent b x) ∧ token (sent b x) = b.back ||| 4 ∧
    (sent b x).back = token b &&& 3 ∧ (sent b x).data b.front = b.data b.front ∧
    (sent b x).data (sent b x).middle = x :=
  ⟨⟨s.pending,s.consumer,s.producer,s.reserved.symm,s.separate.symm,s.exclusive.symm⟩,
    rfl,(token_rule b s).1.symm,ite_eq_right s.exclusive,ite_eq_left rfl⟩

theorem take_rule (s : Safe b) (f : b.fresh = true) :
    Safe (taken b) ∧ token (taken b) = b.front ∧ token b ≠ 0 ∧
    (taken b).front = token b &&& 3 ∧ (taken b).data (taken b).front = b.data b.middle :=
  ⟨⟨s.producer,s.pending,s.consumer,s.separate,s.exclusive,s.reserved.symm⟩,
    rfl,by rw [token,ite_eq_left f];exact (bits _ s.pending).2.2.2.2,
    (token_rule b s).1.symm,rfl⟩

-- Producer may post arbitrarily many results after the consumer samples
-- the fresh flag. The successful exchange acquires the last of them.
def posts (b : Box α) : List α → Box α
  | [] => b
  | x::xs => posts (sent b x) xs

theorem progress (s : Safe b) (xs : List α) :
    Safe (posts b xs) ∧ (posts b xs).front = b.front ∧
    (posts b xs).data b.front = b.data b.front ∧
    (b.fresh = true → (posts b xs).fresh = true) ∧
    (posts b xs).data (posts b xs).middle = xs.getLast?.getD (b.data b.middle) := by
  induction xs generalizing b with
  | nil => exact ⟨s,rfl,rfl,id,rfl⟩
  | cons x xs ih =>
    obtain ⟨safe,_,_,stable,latest⟩ := publish_rule b s x
    obtain ⟨inv,front,old,f,newest⟩ := ih (sent b x) safe
    refine ⟨inv,front,old.trans stable,fun _ => f rfl,?_⟩
    rw [posts,newest,latest]
    cases xs <;> simp only [List.getLast?_cons] <;> rfl

-- At the linearization points, independently track the last unread
-- result and the last acquired result. Consecutive sends replace pending.
inductive Event (α : Type) where
  | post (x : α)
  | poll

structure Model (α : Type) where
  visible : α
  unread : Option α

def update (m : Model α) : Event α → Model α
  | .post x => ⟨m.visible,some x⟩
  | .poll => ⟨m.unread.getD m.visible,none⟩

def change (b : Box α) : Event α → Box α
  | .post x => sent b x
  | .poll => if b.fresh then taken b else b

def view : Model α := ⟨b.data b.front,if b.fresh then some (b.data b.middle) else none⟩

theorem schedule (s : Safe b) (es : List (Event α)) :
    Safe (es.foldl change b) ∧ view (es.foldl change b) = es.foldl update (view b) := by
  induction es generalizing b with
  | nil => exact ⟨s,rfl⟩
  | cons e es ih =>
    have step : Safe (change b e) ∧ view (change b e) = update (view b) e := by
      cases e with
      | post x =>
        obtain ⟨ok,_,_,stable,latest⟩ := publish_rule b s x
        refine ⟨ok,?_⟩
        change Model.mk ((sent b x).data b.front) (some ((sent b x).data (sent b x).middle)) = _
        rw [stable,latest];rfl
      | poll =>
        cases f : b.fresh
        · simp [change,f,s,view,update]
        · simp only [change,f,ite_true]
          exact ⟨(take_rule b s f).1,by simp [view,update,taken,f]⟩
    rw [List.foldl_cons,List.foldl_cons,←step.2]
    exact ih _ step.1

theorem initial (data : W → α) (es : List (Event α)) :
    Safe (es.foldl change (init data)) ∧
    view (es.foldl change (init data)) = es.foldl update ⟨data 1,none⟩ :=
  schedule _ (by constructor <;> simp [init]) es
end GlideRV.Channel
