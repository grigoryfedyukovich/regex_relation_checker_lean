module

public import RegexRel.SourceMatch.Trust.NativeLoan14

/-! Address-local agreement for successful traces of native memory mutations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRetention14

open NativeLoan14
open MirBorrow14 (Kind)

def AgreesAt (address : Nat) (before after : Memory α) : Prop :=
  after.atAddress address = before.atAddress address

theorem AgreesAt.refl (address : Nat) (m : Memory α) : AgreesAt address m m := rfl

theorem AgreesAt.trans {address : Nat} {before mid after : Memory α}
    (first : AgreesAt address before mid) (second : AgreesAt address mid after) :
    AgreesAt address before after :=
  Eq.trans second first

theorem AgreesAt.locate_eq {address : Nat} {before after : Memory α}
    (same : AgreesAt address before after) (p : Place) :
    locate after address p = locate before address p := by
  unfold AgreesAt at same
  simp only [locate, same]

theorem AgreesAt.locateLoan_eq {address : Nat} {before after : Memory α}
    (same : AgreesAt address before after) (r : Pointer) :
    locateLoan after address r = locateLoan before address r := by
  simp only [locateLoan, same.locate_eq r.place]

theorem AgreesAt.read_eq {address : Nat} {before after : Memory α}
    (same : AgreesAt address before after) (r : Pointer) :
    read after address r = read before address r := by
  simp only [NativeLoan14.read, same.locateLoan_eq r]

theorem AgreesAt.observe_eq {address : Nat} {before after : Memory α}
    (same : AgreesAt address before after) :
    observe after address = observe before address := by
  unfold AgreesAt at same
  simp only [observe, same]

theorem AgreesAt.release_of_locateLoan {address : Nat} {before after : Memory α}
    {r : Pointer} {a : Allocation α} (same : AgreesAt address before after)
    (active : locateLoan before address r = some a) :
    release after address r = some (store after address (some {a with stack := a.stack.tail})) := by
  simp [release, same.locateLoan_eq r, active]

theorem AgreesAt.release_same_observation {address : Nat} {before after : Memory α}
    (same : AgreesAt address before after) (r : Pointer) :
    (release after address r).bind (observe · address) =
      (release before address r).bind (observe · address) := by
  simp only [release, same.locateLoan_eq r]
  cases locateLoan before address r <;> simp

/-- Mutation commands retain the place or pointer that the caller supplies.
A trace tracks the resulting memories. -/
inductive Mutation (α : Type) where
  | allocate (address : Nat) (value : α)
  | free (address : Nat) (p : Place)
  | borrow (address : Nat) (p : Place) (kind : Kind)
  | reborrowShared (address : Nat) (r : Pointer)
  | write (address : Nat) (r : Pointer) (value : α)
  | release (address : Nat) (r : Pointer)
  | replace (address : Nat) (p : Place) (value : Option α)

def Mutation.address : Mutation α → Nat
  | .allocate address _ | .free address _ | .borrow address _ _ |
    .reborrowShared address _ | .write address _ _ | .release address _ |
    .replace address _ _ => address

def Mutation.run (m : Memory α) : Mutation α → Option (Memory α)
  | .allocate address value => (NativeLoan14.allocate m address value).map Prod.snd
  | .free address p => NativeLoan14.free m address p
  | .borrow address p kind => (NativeLoan14.borrow m address p kind).map Prod.snd
  | .reborrowShared address r => (NativeLoan14.reborrowShared m address r).map Prod.snd
  | .write address r value => NativeLoan14.write m address r value
  | .release address r => NativeLoan14.release m address r
  | .replace address p value => (NativeLoan14.replace m address p value).map Prod.snd

private theorem borrow_frame {m after : Memory α} {address : Nat} {p : Place}
    {r : Pointer} {kind : Kind} (done : borrow m address p kind = some (r, after)) :
    PreservesElsewhere m after address := by
  cases found : locate m address p with
  | none => simp [borrow, found] at done
  | some a =>
    simp [borrow, found] at done
    obtain ⟨_, _, rfl⟩ := done
    exact fun _ h => store_elsewhere _ _ _ _ h

private theorem reborrow_frame {m after : Memory α} {address : Nat} {r child : Pointer}
    (done : reborrowShared m address r = some (child, after)) :
    PreservesElsewhere m after address := by
  cases found : locateLoan m address r with
  | none => simp [reborrowShared, found] at done
  | some a =>
    simp [reborrowShared, found] at done
    obtain ⟨_, _, rfl⟩ := done
    exact fun _ h => store_elsewhere _ _ _ _ h

private theorem release_frame {m after : Memory α} {address : Nat} {r : Pointer}
    (done : release m address r = some after) :
    PreservesElsewhere m after address := by
  cases found : locateLoan m address r with
  | none => simp [release, found] at done
  | some a =>
    simp [release, found] at done
    subst after
    exact fun _ h => store_elsewhere _ _ _ _ h

private theorem replace_frame {m after : Memory α} {address : Nat} {p newPlace : Place}
    {value : Option α} (done : replace m address p value = some (newPlace, after)) :
    PreservesElsewhere m after address := by
  cases found : locate m address p with
  | none => simp [replace, found] at done
  | some a =>
    simp [replace, found] at done
    obtain ⟨_, _, rfl⟩ := done
    exact fun _ h => store_elsewhere _ _ _ _ h

private theorem frame_of_map_snd {result : Option (β × Memory α)} {m after : Memory α}
    {address : Nat} (done : result.map Prod.snd = some after)
    (frame : ∀ r m', result = some (r, m') → PreservesElsewhere m m' address) :
    PreservesElsewhere m after address := by
  cases result with
  | none => simp at done
  | some pair =>
    obtain ⟨r, m'⟩ := pair
    simp at done
    subst after
    exact frame r m' rfl

theorem Mutation.run_frame {m after : Memory α} {mutation : Mutation α}
    (done : mutation.run m = some after) : PreservesElsewhere m after mutation.address := by
  cases mutation with
  | allocate address value =>
    exact frame_of_map_snd done fun _ _ result => (allocate_spec result).2.2.2.2
  | free address p => exact (free_spec done).2.2.2
  | borrow address p kind =>
    exact frame_of_map_snd done fun _ _ result => borrow_frame result
  | reborrowShared address r =>
    exact frame_of_map_snd done fun _ _ result => reborrow_frame result
  | write address r value =>
    obtain ⟨_, _, _, _, _, _, _, _, frame⟩ := write_spec done
    exact frame
  | release address r => exact release_frame done
  | replace address p value =>
    exact frame_of_map_snd done fun _ _ result => replace_frame result

def runTrace (m : Memory α) : List (Mutation α) → Option (Memory α)
  | [] => some m
  | mutation :: rest => (mutation.run m).bind (fun next => runTrace next rest)

theorem runTrace_agreesAt {m after : Memory α} {address : Nat} {mutations : List (Mutation α)}
    (different : ∀ mutation ∈ mutations, mutation.address ≠ address)
    (done : runTrace m mutations = some after) :
    AgreesAt address m after := by
  induction mutations generalizing m with
  | nil =>
    simp [runTrace] at done
    subst after
    exact AgreesAt.refl address m
  | cons mutation rest ih =>
    cases first : mutation.run m with
    | none => simp [runTrace, first] at done
    | some mid =>
      have firstAgreement : AgreesAt address m mid :=
        Mutation.run_frame first address (Ne.symm (different mutation (by simp)))
      exact firstAgreement.trans
        (ih (fun item mem => different item (List.mem_cons_of_mem _ mem))
          (by simpa [runTrace, first] using done))

theorem runTrace_preservesLoan {m after : Memory α} {address : Nat}
    {mutations : List (Mutation α)} {r : Pointer} {a : Allocation α}
    (different : ∀ mutation ∈ mutations, mutation.address ≠ address)
    (done : runTrace m mutations = some after)
    (active : locateLoan m address r = some a) :
    locateLoan after address r = some a ∧ read after address r = a.payload ∧
      release after address r = some (store after address (some {a with stack := a.stack.tail})) := by
  have same := runTrace_agreesAt different done
  exact ⟨(same.locateLoan_eq r).trans active, by rw [same.read_eq r]; simp [NativeLoan14.read, active],
    same.release_of_locateLoan active⟩

private theorem store_commute (m : Memory α) {address other : Nat}
    (different : address ≠ other) (here there : Option (Allocation α)) :
    store (store m address here) other there = store (store m other there) address here := by
  unfold store
  congr 1
  funext j
  by_cases hit : j = address
  · subst j
    simp [different]
  · simp [hit]

private theorem allocate_store_other (m : Memory α) {address other : Nat}
    (different : address ≠ other) (slot : Option (Allocation α)) (value : α) :
    allocate (store m address slot) other value =
      (allocate m other value).map (fun (fresh, after) => (fresh, store after address slot)) := by
  cases found : m.atAddress other with
  | none =>
    have vacant : (store m address slot).atAddress other = none :=
      (store_elsewhere m address other slot (Ne.symm different)).trans found
    let a : Allocation α := ⟨m.nextId, 0, 0, some value, []⟩
    simp only [allocate, found, vacant, Option.isSome_none, Bool.false_eq_true, ite_false]
    change some (place other a,
        {store (store m address slot) other (some a) with nextId := m.nextId + 1}) =
      some (place other a,
        {store (store m other (some a)) address slot with nextId := m.nextId + 1})
    rw [store_commute m different]
  | some a =>
    have occupied : (store m address slot).atAddress other = some a :=
      (store_elsewhere m address other slot (Ne.symm different)).trans found
    simp [allocate, found, occupied]

/-- Borrowing at one address commutes with allocation at a distinct address,
including when either order fails. Successful runs return the same handles and memory. -/
theorem borrow_allocate_run_commute (m : Memory α) {address other : Nat}
    (different : address ≠ other) (p : Place) (kind : Kind) (value : α) :
    (do
      let (r, borrowed) ← borrow m address p kind
      let (fresh, after) ← allocate borrowed other value
      pure (r, fresh, after)) =
    (do
      let (fresh, allocated) ← allocate m other value
      let (r, after) ← borrow allocated address p kind
      pure (r, fresh, after)) := by
  cases new : allocate m other value with
  | none =>
    cases found : locate m address p with
    | none => simp [borrow, found]
    | some a => simp [borrow, found, allocate_store_other m different, new]
  | some result =>
    obtain ⟨fresh, allocated⟩ := result
    have same : AgreesAt address m allocated := (allocate_spec new).2.2.2.2 address different
    cases found : locate m address p with
    | none => simp [borrow, found, same.locate_eq p]
    | some a =>
      by_cases enabled : a.stack = [] ∧ a.payload.isSome = true
      · simp [borrow, found, same.locate_eq p, enabled, allocate_store_other m different, new]
      · simp [borrow, found, same.locate_eq p, enabled]

theorem borrow_allocate_commute {m borrowed allocated : Memory α} {address other : Nat}
    {p fresh : Place} {r : Pointer} {kind : Kind} {value : α}
    (different : address ≠ other)
    (early : borrow m address p kind = some (r, borrowed))
    (new : allocate m other value = some (fresh, allocated)) :
    ∃ after, allocate borrowed other value = some (fresh, after) ∧
      borrow allocated address p kind = some (r, after) := by
  have same : AgreesAt address m allocated := (allocate_spec new).2.2.2.2 address different
  cases found : locate m address p with
  | none => simp [borrow, found] at early
  | some a =>
    simp [borrow, found] at early
    obtain ⟨enabled, rfl, rfl⟩ := early
    refine ⟨store allocated address (some (push a kind)), ?_, ?_⟩
    · simp [allocate_store_other m different, new]
    · simp [borrow, same.locate_eq p, found, enabled]

end RegexRel.SourceMatch.Trust.NativeRetention14
