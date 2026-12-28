module

public import RegexRel.SourceMatch.Trust.NativeHistory14

/-! A finite list of places accounts for the entire allocation registry.
Census identities include the current epoch, even for an uninitialized
reservation. Loan transitions preserve the census, allocation and retirement
edit it, and replacement changes the current place without changing its address. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCensusRegistry14

open NativeLoan14 (Allocation Memory Place Pointer allocate borrow empty free locate locateLoan
  place reborrowShared release replace store write)

def current (m : Memory α) (address : Nat) : Option Place :=
  (m.atAddress address).map (place address)

structure Exact (m : Memory α) (places : List Place) : Prop where
  distinct : places.Nodup
  census : ∀ p, p ∈ places ↔ current m p.address = some p

theorem Exact.slot {m : Memory α} {places : List Place} (exactly : Exact m places)
    {address : Nat} {a : Allocation α} (found : m.atAddress address = some a) :
    place address a ∈ places := by
  apply (exactly.census _).mpr
  simp [current, place, found]

theorem Exact.located {m : Memory α} {places : List Place} (exactly : Exact m places)
    {p : Place} (member : p ∈ places) : ∃ a, locate m p.address p = some a := by
  obtain ⟨a, found, same⟩ := Option.map_eq_some_iff.mp ((exactly.census p).mp member)
  exact ⟨a, by simp [locate, found, same]⟩

theorem Exact.unique {m : Memory α} {places : List Place} (exactly : Exact m places)
    {p q : Place} (first : p ∈ places) (second : q ∈ places)
    (address : p.address = q.address) : p = q := by
  exact Option.some.inj (((exactly.census p).mp first).symm.trans
    (address.symm ▸ (exactly.census q).mp second))

theorem Exact.addresses {m : Memory α} {places : List Place} (exactly : Exact m places) :
    (places.map Place.address).Nodup := by
  have mapped (subset : List Place) (distinct : subset.Nodup)
      (included : ∀ p ∈ subset, p ∈ places) : (subset.map Place.address).Nodup := by
    induction subset with
    | nil => simp
    | cons p rest ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
      apply List.nodup_cons.mpr
      refine ⟨?_, ih tail (fun q member => included q (List.mem_cons_of_mem _ member))⟩
      intro duplicate
      obtain ⟨q, member, same⟩ := List.mem_map.mp duplicate
      have pq := exactly.unique (included p (by simp))
        (included q (List.mem_cons_of_mem _ member)) same.symm
      exact fresh (pq ▸ member)
  exact mapped places exactly.distinct (fun _ member => member)

theorem Exact.perm {m : Memory α} {places reordered : List Place}
    (exactly : Exact m places) (perm : places.Perm reordered) : Exact m reordered :=
  ⟨perm.nodup_iff.mp exactly.distinct, fun p => perm.mem_iff.symm.trans (exactly.census p)⟩

theorem initial : Exact (empty : Memory α) [] := by
  exact ⟨List.nodup_nil, fun _ => by simp [current, empty]⟩

theorem Exact.congr {m : Memory α} {t : Memory β} {places}
    (exactly : Exact m places) (same : ∀ address, current t address = current m address) :
    Exact t places :=
  ⟨exactly.distinct, fun p => (exactly.census p).trans (by rw [same])⟩

def without (address : Nat) (places : List Place) : List Place :=
  places.filter fun p => decide (p.address ≠ address)

theorem mem_without {address p places} : p ∈ without address places ↔
    p ∈ places ∧ p.address ≠ address := by
  simp [without]

theorem without_absent {address places} (absent : address ∉ places.map Place.address) :
    without address places = places := by
  apply List.filter_eq_self.mpr
  intro p mem
  apply decide_eq_true
  intro eq
  exact absent (List.mem_map.mpr ⟨p, mem, eq⟩)

theorem Exact.without_head {m : Memory α} {p places} (exactly : Exact m (p :: places)) :
    without p.address (p :: places) = places := by
  have absent := (List.nodup_cons.mp exactly.addresses).1
  change p.address ∉ places.map Place.address at absent
  have peeled : without p.address (p :: places) = without p.address places := by
    simp only [without, List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ite_false]
  exact peeled.trans (without_absent absent)

/-- At one address a caller may replace a slot or leave it vacant. The returned
list consists of the new occupant, if any, and all former occupants elsewhere. -/
theorem Exact.edit {m t : Memory α} {places address slot}
    (exactly : Exact m places)
    (here : t.atAddress address = slot)
    (frame : NativeLoan14.PreservesElsewhere m t address) :
    Exact t ((slot.map (place address)).toList ++ without address places) := by
  have elsewhere (p : Place) (away : p.address ≠ address) :
      current t p.address = current m p.address :=
    congrArg (Option.map (place p.address)) (frame p.address away)
  have tail : (without address places).Nodup := exactly.distinct.filter _
  cases slot with
  | none =>
    simp only [Option.map_none, Option.toList_none, List.nil_append]
    refine ⟨tail, fun p => ?_⟩
    by_cases hereAddr : p.address = address
    · simp [mem_without, hereAddr, current, here]
    · simp [mem_without, hereAddr, elsewhere p hereAddr, exactly.census p]
  | some a =>
    simp only [Option.map_some, Option.toList_some, List.singleton_append]
    refine ⟨List.nodup_cons.mpr ⟨?_, tail⟩, fun p => ?_⟩
    · simp [mem_without, place]
    · by_cases hereAddr : p.address = address
      · simp [mem_without, hereAddr, current, here, eq_comm]
      · have different : p ≠ place address a := fun h => hereAddr (congrArg Place.address h)
        simp [mem_without, hereAddr, different, elsewhere p hereAddr, exactly.census p]

/-- A local record update that preserves identity and epoch leaves all census
entries in the same order. -/
theorem Exact.keep {m t : Memory α} {places address a b}
    (exactly : Exact m places) (old : m.atAddress address = some a)
    (new : t.atAddress address = some b) (same : place address a = place address b)
    (frame : NativeLoan14.PreservesElsewhere m t address) : Exact t places := by
  apply exactly.congr
  intro q
  by_cases atAddress : q = address
  · subst q
    simp [current, old, new, same]
  · simp [current, frame q atAddress]

theorem Exact.install {m t : Memory α} {places address p a}
    (exactly : Exact m places) (vacant : m.atAddress address = none)
    (here : t.atAddress address = some a) (identified : place address a = p)
    (frame : NativeLoan14.PreservesElsewhere m t address) : Exact t (p :: places) := by
  have allAway : without address places = places := by
    apply List.filter_eq_self.mpr
    intro q member
    apply decide_eq_true
    intro same
    have found := (exactly.census q).mp member
    simp [current, same, vacant] at found
  simpa [allAway, identified] using exactly.edit here frame

theorem Exact.remove {m t : Memory α} {places address}
    (exactly : Exact m places) (vacant : t.atAddress address = none)
    (frame : NativeLoan14.PreservesElsewhere m t address) :
    Exact t (without address places) := by
  simpa using exactly.edit vacant frame

theorem Exact.update {m t : Memory α} {places address p a}
    (exactly : Exact m places) (here : t.atAddress address = some a)
    (identified : place address a = p)
    (frame : NativeLoan14.PreservesElsewhere m t address) :
    Exact t (p :: without address places) := by
  simpa [identified] using exactly.edit here frame

theorem allocated {m t : Memory α} {places address value p}
    (exactly : Exact m places) (ran : allocate m address value = some (p, t)) :
    Exact t (p :: places) ∧ NativeHistory14.Future m t := by
  refine ⟨?_, NativeHistory14.allocated ran⟩
  obtain ⟨vacant, _, _, _, _⟩ := NativeLoan14.allocate_spec ran
  simp [allocate, vacant] at ran
  obtain ⟨rfl, rfl⟩ := ran
  exact exactly.install vacant (NativeLoan14.store_here ..) rfl
    (fun _ away => NativeLoan14.store_elsewhere _ _ _ _ away)

theorem freed {m t : Memory α} {places address p}
    (exactly : Exact m places) (valid : NativeRegistry14.Valid m)
    (ran : free m address p = some t) :
    Exact t (without address places) ∧ NativeHistory14.Future m t ∧ NativeHistory14.Gone t p := by
  obtain ⟨_, vacant, _, frame⟩ := NativeLoan14.free_spec ran
  exact ⟨exactly.remove vacant frame, NativeHistory14.freed ran, NativeHistory14.free_gone valid ran⟩

theorem borrowed {m t : Memory α} {places address p kind ptr}
    (exactly : Exact m places) (ran : borrow m address p kind = some (ptr, t)) :
    Exact t places ∧ NativeHistory14.Future m t := by
  refine ⟨?_, NativeHistory14.borrowed ran⟩
  unfold borrow at ran
  obtain ⟨a, found, ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · cases ran
    exact exactly.keep (NativeLoan14.locate_sound found).1 (NativeLoan14.store_here ..) rfl
      (fun _ away => NativeLoan14.store_elsewhere _ _ _ _ away)
  · contradiction

theorem reborrowed {m t : Memory α} {places address ptr child}
    (exactly : Exact m places) (ran : reborrowShared m address ptr = some (child, t)) :
    Exact t places ∧ NativeHistory14.Future m t := by
  refine ⟨?_, NativeHistory14.reborrowed ran⟩
  unfold reborrowShared at ran
  obtain ⟨a, found, ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · cases ran
    exact exactly.keep (NativeLoan14.locateLoan_sound found).1 (NativeLoan14.store_here ..) rfl
      (fun _ away => NativeLoan14.store_elsewhere _ _ _ _ away)
  · contradiction

theorem written {m t : Memory α} {places address ptr value}
    (exactly : Exact m places) (ran : write m address ptr value = some t) :
    Exact t places ∧ NativeHistory14.Future m t := by
  obtain ⟨_, old, _, _, _, _, new, _, frame⟩ := NativeLoan14.write_spec ran
  exact ⟨exactly.keep old new rfl frame, NativeHistory14.written ran⟩

theorem release_exact {m t : Memory α} {places address ptr}
    (exactly : Exact m places) (ran : release m address ptr = some t) : Exact t places := by
  unfold release at ran
  obtain ⟨_, found, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  exact exactly.keep (NativeLoan14.locateLoan_sound found).1 (NativeLoan14.store_here ..) rfl
    (fun _ away => NativeLoan14.store_elsewhere _ _ _ _ away)

theorem released {m t : Memory α} {places address ptr}
    (exactly : Exact m places) (valid : NativeRegistry14.Valid m)
    (ran : release m address ptr = some t) :
    Exact t places ∧ NativeHistory14.Future m t ∧ NativeHistory14.Expired t ptr :=
  ⟨release_exact exactly ran, NativeHistory14.released ran, NativeHistory14.release_expired valid ran⟩

theorem replaced {m t : Memory α} {places address p value q}
    (exactly : Exact m places) (valid : NativeRegistry14.Valid m)
    (ran : replace m address p value = some (q, t)) :
    Exact t (q :: without address places) ∧
      NativeHistory14.Future m t ∧ NativeHistory14.Gone t p := by
  refine ⟨?_, NativeHistory14.replaced ran, NativeHistory14.replace_gone valid ran⟩
  unfold replace at ran
  obtain ⟨a, found, ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · cases ran
    exact exactly.update (NativeLoan14.store_here ..) rfl
      (fun _ away => NativeLoan14.store_elsewhere _ _ _ _ away)
  · contradiction

end RegexRel.SourceMatch.Trust.NativeCensusRegistry14
