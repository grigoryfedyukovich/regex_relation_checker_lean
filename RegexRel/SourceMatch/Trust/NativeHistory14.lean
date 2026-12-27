module

public import RegexRel.SourceMatch.Trust.NativeRegistry14
public import RegexRel.SourceMatch.Trust.NativeRetention14

/-! Persistent history of the native registry. This relation allows address
reuse. Any old identity still present at a given address descends from the
previous record there. An unchanged epoch must retain earlier retirements. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeHistory14
open NativeLoan14
open NativeRegistry14 (Valid Retired)
open NativeRetention14 (Mutation runTrace)

structure Follows (a b : Allocation α) : Prop where
  identity : a.id = b.id
  epoch : a.epoch ≤ b.epoch
  tokens : a.epoch = b.epoch → ∀ n, Retired a n → Retired b n

theorem Follows.refl (a : Allocation α) : Follows a a :=
  ⟨rfl,Nat.le_refl _,fun _ _ h => h⟩

theorem Follows.trans {a b c : Allocation α} (ab : Follows a b) (bc : Follows b c) :
    Follows a c := by
  refine ⟨ab.identity.trans bc.identity,Nat.le_trans ab.epoch bc.epoch,?_⟩
  intro same n h
  have x := ab.epoch
  have y := bc.epoch
  exact bc.tokens (by omega) n (ab.tokens (by omega) n h)

structure Future (m t : Memory α) : Prop where
  counter : m.nextId ≤ t.nextId
  origin : ∀ k a, t.atAddress k = some a → a.id < m.nextId →
    ∃ old, m.atAddress k = some old ∧ Follows old a

theorem Future.refl (m : Memory α) : Future m m :=
  ⟨Nat.le_refl _,fun _ a slot _ => ⟨a,slot,Follows.refl _⟩⟩

theorem Future.trans {m t u : Memory α} (mt : Future m t) (tu : Future t u) :
    Future m u := by
  refine ⟨Nat.le_trans mt.counter tu.counter,?_⟩
  intro k a slot past
  obtain ⟨b,h,ba⟩ := tu.origin k a slot (Nat.lt_of_lt_of_le past mt.counter)
  obtain ⟨c,g,cb⟩ := mt.origin k b h (ba.identity.symm ▸ past)
  exact ⟨c,g,cb.trans ba⟩

theorem transition {m : Memory α} {k a b} (found : m.atAddress k = some a)
    (change : Follows a b) : Future m (store m k (some b)) := by
  refine ⟨Nat.le_refl _,?_⟩
  intro j c hc _
  by_cases same : j = k
  · subst j
    rw [store_here] at hc
    cases hc
    exact ⟨a,found,change⟩
  · rw [store_elsewhere _ _ _ _ same] at hc
    exact ⟨_,hc,Follows.refl _⟩

theorem allocated {m t : Memory α} {k value p}
    (done : allocate m k value = some (p,t)) : Future m t := by
  obtain ⟨empty,_,_,_,_⟩ := allocate_spec done
  simp [allocate,empty] at done
  obtain ⟨_,rfl⟩ := done
  refine ⟨Nat.le_succ _,?_⟩
  intro j a slot past
  by_cases same : j = k
  · simp [store,same] at slot
    subst a
    exact False.elim ((Nat.lt_irrefl _) past)
  · exact ⟨a,by simpa [store,same] using slot,Follows.refl _⟩

theorem freed {m t : Memory α} {k p} (done : free m k p = some t) : Future m t := by
  obtain ⟨_,gone,eq,frame⟩ := free_spec done
  refine ⟨Nat.le_of_eq eq.symm,?_⟩
  intro j a slot _
  have other : j ≠ k := by rintro rfl; simp [gone] at slot
  exact ⟨a,(frame j other).symm.trans slot,Follows.refl _⟩

theorem borrowed {m t : Memory α} {k p kind l}
    (done : borrow m k p kind = some (l,t)) : Future m t := by
  unfold borrow at done
  obtain ⟨a,h,done⟩ := Option.bind_eq_some_iff.mp done
  split at done
  · cases done
    apply transition (locate_sound h).1
    exact ⟨rfl,Nat.le_refl _,fun _ _ r => NativeRegistry14.retired_push r kind⟩
  · contradiction

theorem reborrowed {m t : Memory α} {k p l}
    (done : reborrowShared m k p = some (l,t)) : Future m t := by
  unfold reborrowShared at done
  obtain ⟨a,h,done⟩ := Option.bind_eq_some_iff.mp done
  split at done
  · cases done
    apply transition (locateLoan_sound h).1
    exact ⟨rfl,Nat.le_refl _,fun _ _ r => NativeRegistry14.retired_push r .shared⟩
  · contradiction

theorem written {m t : Memory α} {k p value}
    (done : write m k p value = some t) : Future m t := by
  unfold write at done
  obtain ⟨a,h,done⟩ := Option.bind_eq_some_iff.mp done
  split at done
  · cases done
    apply transition (locateLoan_sound h).1
    exact ⟨rfl,Nat.le_refl _,fun _ _ r => r⟩
  · contradiction

theorem released {m t : Memory α} {k p}
    (done : release m k p = some t) : Future m t := by
  unfold release at done
  obtain ⟨a,h,done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  apply transition (locateLoan_sound h).1
  exact ⟨rfl,Nat.le_refl _,fun _ _ r => NativeRegistry14.retired_tail r⟩

theorem replaced {m t : Memory α} {k p value q}
    (done : replace m k p value = some (q,t)) : Future m t := by
  unfold replace at done
  obtain ⟨a,h,done⟩ := Option.bind_eq_some_iff.mp done
  split at done
  · cases done
    apply transition (locate_sound h).1
    exact ⟨rfl,Nat.le_succ _,fun bad => False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) bad)⟩
  · contradiction

theorem mutation {m t : Memory α} {op : Mutation α}
    (ok : Valid m) (ran : op.run m = some t) : Future m t ∧ Valid t := by
  cases op with
  | allocate k v =>
    obtain ⟨⟨p,w⟩,done,rfl⟩ := Option.map_eq_some_iff.mp ran
    exact ⟨allocated done,NativeRegistry14.allocate_valid ok done⟩
  | free k p => exact ⟨freed ran,NativeRegistry14.free_valid ok ran⟩
  | borrow k p kind =>
    obtain ⟨⟨r,w⟩,done,rfl⟩ := Option.map_eq_some_iff.mp ran
    exact ⟨borrowed done,NativeRegistry14.borrow_valid ok done⟩
  | reborrowShared k p =>
    obtain ⟨⟨r,w⟩,done,rfl⟩ := Option.map_eq_some_iff.mp ran
    exact ⟨reborrowed done,NativeRegistry14.reborrow_valid ok done⟩
  | release k p => exact ⟨released ran,NativeRegistry14.release_valid ok ran⟩
  | write k p v => exact ⟨written ran,NativeRegistry14.write_valid ok ran⟩
  | replace k p v =>
    obtain ⟨⟨r,w⟩,done,rfl⟩ := Option.map_eq_some_iff.mp ran
    exact ⟨replaced done,NativeRegistry14.replace_valid ok done⟩

theorem trace {m t : Memory α} {ops}
    (ok : Valid m) (ran : runTrace m ops = some t) : Future m t ∧ Valid t := by
  induction ops generalizing m with
  | nil =>
    cases ran
    exact ⟨Future.refl _,ok⟩
  | cons op ops ih =>
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨a,v⟩ := mutation ok first
    obtain ⟨b,u⟩ := ih v rest
    exact ⟨a.trans b,u⟩

/-- A freed or superseded owner, not merely a suspended reference. -/
def Gone (m : Memory α) (p : Place) : Prop :=
  p.id < m.nextId ∧ ∀ a, m.atAddress p.address = some a → a.id = p.id → p.epoch < a.epoch

theorem Gone.later {m t : Memory α} {p} (dead : Gone m p) (later : Future m t) : Gone t p := by
  refine ⟨Nat.lt_of_lt_of_le dead.1 later.counter,?_⟩
  intro a slot id
  obtain ⟨b,h,ba⟩ := later.origin _ a slot (id.symm ▸ dead.1)
  exact Nat.lt_of_lt_of_le (dead.2 b h (ba.identity.trans id)) ba.epoch

theorem Gone.reject {m : Memory α} {p} (dead : Gone m p) :
    locate m p.address p = none := by
  cases h : locate m p.address p with
  | none => rfl
  | some a =>
    obtain ⟨atp,eq⟩ := locate_sound h
    have lt := dead.2 _ atp (congrArg Place.id eq)
    exact False.elim ((Nat.ne_of_gt lt) (congrArg Place.epoch eq))

theorem free_gone {m t : Memory α} {k p} (ok : Valid m) (done : free m k p = some t) :
    Gone t p := by
  obtain ⟨⟨a,slot,rfl,_⟩,gone,counter,_⟩ := free_spec done
  exact ⟨counter.symm ▸ NativeRegistry14.id_lt_nextId ok slot,fun _ e => by
    change t.atAddress k = _ at e
    simp [gone] at e⟩

theorem replace_gone {m t : Memory α} {k p value q}
    (ok : Valid m) (done : replace m k p value = some (q,t)) : Gone t p := by
  cases h : locate m k p with
  | none => simp [replace,h] at done
  | some a =>
    obtain ⟨slot,rfl⟩ := locate_sound h
    simp [replace,h] at done
    obtain ⟨_,_,rfl⟩ := done
    refine ⟨NativeRegistry14.id_lt_nextId ok slot,?_⟩
    intro b found _
    rw [show (place k a).address = k from rfl,store_here] at found
    cases found
    exact Nat.lt_succ_self _

/-- A loan is permanently dead when its owner is gone, or the token
was retired in a still current epoch. Suspended parent loans do not qualify. -/
def Expired (m : Memory α) (ptr : Pointer) : Prop :=
  ptr.place.id < m.nextId ∧ ∀ a, m.atAddress ptr.place.address = some a →
    a.id = ptr.place.id → ptr.place.epoch < a.epoch ∨
      (a.epoch = ptr.place.epoch ∧ Retired a ptr.loan.token)

theorem Gone.expired {m : Memory α} {ptr : Pointer} (gone : Gone m ptr.place) : Expired m ptr :=
  ⟨gone.1,fun a h id => Or.inl (gone.2 a h id)⟩

theorem Expired.later {m t : Memory α} {ptr} (dead : Expired m ptr) (later : Future m t) :
    Expired t ptr := by
  refine ⟨Nat.lt_of_lt_of_le dead.1 later.counter,?_⟩
  intro a slot id
  obtain ⟨b,h,ba⟩ := later.origin _ a slot (id.symm ▸ dead.1)
  rcases dead.2 b h (ba.identity.trans id) with past | ⟨same,ret⟩
  · exact Or.inl (Nat.lt_of_lt_of_le past ba.epoch)
  · rcases Nat.eq_or_lt_of_le ba.epoch with eq | lt
    · exact Or.inr ⟨eq.symm.trans same,ba.tokens eq _ ret⟩
    · exact Or.inl (same ▸ lt)

theorem release_expired {m t : Memory α} {k ptr} (ok : Valid m)
    (done : release m k ptr = some t) : Expired t ptr := by
  obtain ⟨a,h,e,ret⟩ := NativeRegistry14.release_retires ok done
  have small := NativeRegistry14.id_lt_nextId (NativeRegistry14.release_valid ok done) h
  unfold Expired
  rw [← e]
  exact ⟨small,fun b slot _ => by
    cases h.symm.trans slot
    exact Or.inr ⟨rfl,ret⟩⟩

theorem Expired.reject {m : Memory α} {ptr} (dead : Expired m ptr) :
    locateLoan m ptr.place.address ptr = none := by
  cases h : locateLoan m ptr.place.address ptr with
  | none => rfl
  | some a =>
    obtain ⟨slot,id,head⟩ := locateLoan_sound h
    rcases dead.2 _ slot (congrArg Place.id id) with past | ⟨_,revoked⟩
    · exact False.elim ((Nat.ne_of_gt past) (congrArg Place.epoch id))
    · have mem := List.mem_of_mem_head? (show ptr.loan ∈ a.stack.head? from head)
      exact False.elim (revoked.2 (List.mem_map_of_mem mem))

theorem no_revival {m t : Memory α} {ops ptr}
    (ok : Valid m) (dead : Expired m ptr) (ran : runTrace m ops = some t) :
    read t ptr.place.address ptr = none ∧ release t ptr.place.address ptr = none ∧
    reborrowShared t ptr.place.address ptr = none ∧
    ∀ value, write t ptr.place.address ptr value = none := by
  have blocked := (dead.later (trace ok ran).1).reject
  simp [NativeLoan14.read, release, reborrowShared, write, blocked]

end RegexRel.SourceMatch.Trust.NativeHistory14
