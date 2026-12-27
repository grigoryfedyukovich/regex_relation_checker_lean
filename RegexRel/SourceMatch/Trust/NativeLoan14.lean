module

public import RegexRel.SourceMatch.Trust.MirBorrow14

/-! Address-indexed allocation and scoped loan refinement. Each address denotes
one typed storage slot. A place carries both the allocation identity and its
epoch. A pointer also carries the issued loan, which must be at the top of the
live stack to access or release it. The payload is a typed value, with absent
payload representing uninitialized storage. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeLoan14

open MirBorrow14 (Kind Loan)

structure Allocation (α : Type) where
  id : Nat
  epoch : Nat
  nextLoan : Nat
  payload : Option α
  stack : List Loan

structure Memory (α : Type) where
  nextId : Nat
  atAddress : Nat → Option (Allocation α)

structure Place where
  address : Nat
  id : Nat
  epoch : Nat
  deriving DecidableEq, Repr

structure Pointer where
  place : Place
  loan : Loan
  deriving DecidableEq, Repr

def empty : Memory α := ⟨0, fun _ => none⟩

def store (m : Memory α) (address : Nat) (slot : Option (Allocation α)) : Memory α :=
  {m with atAddress := fun j => if j = address then slot else m.atAddress j}

def place (address : Nat) (a : Allocation α) : Place := ⟨address, a.id, a.epoch⟩

def allocate (m : Memory α) (address : Nat) (value : α) :
    Option (Place × Memory α) := do
  if (m.atAddress address).isSome then none
  else
    let a : Allocation α := ⟨m.nextId, 0, 0, some value, []⟩
    return (place address a, {store m address (some a) with nextId := m.nextId + 1})

def locate (m : Memory α) (address : Nat) (p : Place) : Option (Allocation α) := do
  let a ← m.atAddress address
  if place address a = p then some a else none

def locateLoan (m : Memory α) (address : Nat) (r : Pointer) : Option (Allocation α) := do
  let a ← locate m address r.place
  if a.stack.head? = some r.loan then some a else none

def issue (address : Nat) (a : Allocation α) (kind : Kind) : Pointer :=
  ⟨place address a, ⟨a.nextLoan, kind⟩⟩

def push (a : Allocation α) (kind : Kind) : Allocation α :=
  {a with nextLoan := a.nextLoan + 1, stack := ⟨a.nextLoan, kind⟩ :: a.stack}

def borrow (m : Memory α) (address : Nat) (p : Place) (kind : Kind) :
    Option (Pointer × Memory α) := do
  let a ← locate m address p
  if a.stack.isEmpty && a.payload.isSome then
    return (issue address a kind, store m address (some (push a kind)))
  else none

def reborrowShared (m : Memory α) (address : Nat) (r : Pointer) :
    Option (Pointer × Memory α) := do
  let a ← locateLoan m address r
  if a.payload.isSome then
    return (issue address a .shared, store m address (some (push a .shared)))
  else none

def read (m : Memory α) (address : Nat) (r : Pointer) : Option α := do
  let a ← locateLoan m address r
  a.payload

def write (m : Memory α) (address : Nat) (r : Pointer) (value : α) : Option (Memory α) := do
  let a ← locateLoan m address r
  if decide (r.loan.kind = .exclusive) && a.payload.isSome then
    return store m address (some {a with payload := some value})
  else none

def release (m : Memory α) (address : Nat) (r : Pointer) : Option (Memory α) := do
  let a ← locateLoan m address r
  return store m address (some {a with stack := a.stack.tail})

def replace (m : Memory α) (address : Nat) (p : Place) (value : Option α) :
    Option (Place × Memory α) := do
  let a ← locate m address p
  if a.stack.isEmpty then
    let b := {a with epoch := a.epoch + 1, payload := value}
    return (place address b, store m address (some b))
  else none

def free (m : Memory α) (address : Nat) (p : Place) : Option (Memory α) := do
  let a ← locate m address p
  if a.stack.isEmpty then some (store m address none) else none

def project (a : Allocation α) : MirBorrow14.Cell α :=
  ⟨a.id, a.epoch, a.nextLoan, a.payload, a.stack⟩

def projectRef (r : Pointer) : MirBorrow14.Ref := ⟨r.place.id, r.place.epoch, r.loan⟩

def observe (m : Memory α) (address : Nat) : Option (MirBorrow14.Cell α) :=
  (m.atAddress address).map project

def observeLoan (address : Nat) (result : Pointer × Memory α) :
    Option (MirBorrow14.Ref × MirBorrow14.Cell α) :=
  (observe result.2 address).map fun c => (projectRef result.1, c)

@[simp] theorem store_here (m : Memory α) (address : Nat) (slot : Option (Allocation α)) :
    (store m address slot).atAddress address = slot := by simp [store]

@[simp] theorem store_elsewhere (m : Memory α) (address other : Nat)
    (slot : Option (Allocation α)) (hne : other ≠ address) :
    (store m address slot).atAddress other = m.atAddress other := by simp [store, hne]

@[simp] theorem project_push (a : Allocation α) (kind : Kind) :
    project (push a kind) = MirBorrow14.push (project a) kind := rfl

@[simp] theorem project_issue (address : Nat) (a : Allocation α) (kind : Kind) :
    projectRef (issue address a kind) = MirBorrow14.handle (project a) kind := rfl

@[simp] theorem observe_store (m : Memory α) (address : Nat) (slot : Option (Allocation α)) :
    observe (store m address slot) address = slot.map project := by simp [observe]

theorem locate_eq (m : Memory α) (address : Nat) (p : Place) (a : Allocation α)
    (found : m.atAddress address = some a) :
    locate m address p = if place address a = p then some a else none := by
  simp [locate, found]

theorem locateLoan_eq (m : Memory α) (address : Nat) (r : Pointer) (a : Allocation α)
    (found : m.atAddress address = some a) (atTarget : r.place.address = address) :
    locateLoan m address r =
      if MirBorrow14.active (project a) (projectRef r) then some a else none := by
  rcases r with ⟨⟨target, owner, epoch⟩, loan⟩
  change target = address at atTarget
  subst target
  simp only [locateLoan, locate_eq _ _ _ _ found, place, Place.mk.injEq,
    true_and, MirBorrow14.active, project, projectRef]
  split <;> rename_i matching
  · simp [matching]
  · have inactive : ¬ (a.id = owner ∧ a.epoch = epoch ∧ a.stack.head? = some loan) :=
      fun h => matching ⟨h.1, h.2.1⟩
    simp [inactive]

theorem borrow_refines (m : Memory α) (address : Nat) (a : Allocation α) (kind : Kind)
    (found : m.atAddress address = some a) :
    (borrow m address (place address a) kind).bind (observeLoan address) =
      MirBorrow14.borrow (project a) kind := by
  cases stack : a.stack <;> cases payload : a.payload <;>
    simp [borrow, locate_eq _ _ _ _ found, MirBorrow14.borrow, project,
      stack, payload, observeLoan, push, MirBorrow14.push, MirBorrow14.handle]

theorem reborrow_refines (m : Memory α) (address : Nat) (r : Pointer) (a : Allocation α)
    (found : m.atAddress address = some a) (atTarget : r.place.address = address) :
    (reborrowShared m address r).bind (observeLoan address) =
      MirBorrow14.reborrowShared (project a) (projectRef r) := by
  simp only [reborrowShared, locateLoan_eq _ _ _ _ found atTarget, MirBorrow14.reborrowShared]
  cases current : MirBorrow14.active (project a) (projectRef r) <;>
    simp [project]
  split <;> simp [observeLoan, project, push, MirBorrow14.push, MirBorrow14.handle]

theorem read_refines (m : Memory α) (address : Nat) (r : Pointer) (a : Allocation α)
    (found : m.atAddress address = some a) (atTarget : r.place.address = address) :
    read m address r = MirBorrow14.read (project a) (projectRef r) := by
  simp [read, locateLoan_eq _ _ _ _ found atTarget, MirBorrow14.read]
  split <;> simp [project]

theorem write_refines (m : Memory α) (address : Nat) (r : Pointer) (a : Allocation α)
    (value : α) (found : m.atAddress address = some a) (atTarget : r.place.address = address) :
    (write m address r value).bind (fun after => observe after address) =
      MirBorrow14.write (project a) (projectRef r) value := by
  simp only [write, locateLoan_eq _ _ _ _ found atTarget, MirBorrow14.write]
  cases MirBorrow14.active (project a) (projectRef r) <;> simp [project, projectRef]
  by_cases exclusive : r.loan.kind = .exclusive <;> simp [exclusive]
  split <;> simp [project]

theorem release_refines (m : Memory α) (address : Nat) (r : Pointer) (a : Allocation α)
    (found : m.atAddress address = some a) (atTarget : r.place.address = address) :
    (release m address r).bind (fun after => observe after address) =
      MirBorrow14.release (project a) (projectRef r) := by
  simp [release, locateLoan_eq _ _ _ _ found atTarget, MirBorrow14.release]
  split <;> simp [project]

theorem replace_refines (m : Memory α) (address : Nat) (a : Allocation α)
    (value : Option α) (found : m.atAddress address = some a) :
    (replace m address (place address a) value).bind (fun result => observe result.2 address) =
      MirBorrow14.replace (project a) value := by
  cases stack : a.stack <;>
    simp [replace, locate_eq _ _ _ _ found, MirBorrow14.replace, project, stack]

theorem locate_sound {m : Memory α} {address : Nat} {p : Place} {a : Allocation α}
    (ok : locate m address p = some a) :
    m.atAddress address = some a ∧ place address a = p := by
  cases found : m.atAddress address with
  | none => simp [locate, found] at ok
  | some b =>
    by_cases same : place address b = p
    · simp [locate, found, same] at ok
      subst a
      exact ⟨rfl, same⟩
    · simp [locate, found, same] at ok

theorem locateLoan_sound {m : Memory α} {address : Nat} {r : Pointer} {a : Allocation α}
    (ok : locateLoan m address r = some a) :
    m.atAddress address = some a ∧ place address a = r.place ∧ a.stack.head? = some r.loan := by
  cases found : locate m address r.place with
  | none => simp [locateLoan, found] at ok
  | some b =>
    by_cases same : b.stack.head? = some r.loan
    · simp [locateLoan, found, same] at ok
      subst a
      exact ⟨(locate_sound found).1, (locate_sound found).2, same⟩
    · simp [locateLoan, found, same] at ok

theorem locate_rejects_wrong_address (m : Memory α) (address : Nat) (p : Place)
    (wrong : p.address ≠ address) : locate m address p = none := by
  cases found : m.atAddress address with
  | none => simp [locate, found]
  | some a =>
    have different : place address a ≠ p := fun h => wrong (congrArg Place.address h).symm
    simp [locate, found, different]

theorem locate_rejects_foreign_id (m : Memory α) (address : Nat) (p : Place) (a : Allocation α)
    (found : m.atAddress address = some a) (foreignId : p.id ≠ a.id) :
    locate m address p = none := by
  have different : place address a ≠ p := fun h => foreignId (congrArg Place.id h).symm
  simp [locate, found, different]

theorem locate_rejects_stale_epoch (m : Memory α) (address : Nat) (p : Place) (a : Allocation α)
    (found : m.atAddress address = some a) (stale : p.epoch ≠ a.epoch) :
    locate m address p = none := by
  have different : place address a ≠ p := fun h => stale (congrArg Place.epoch h).symm
  simp [locate, found, different]

theorem missing_loan_refused (m : Memory α) (address : Nat) (r : Pointer) (value : α)
    (missing : locateLoan m address r = none) :
    read m address r = none ∧ write m address r value = none ∧
      reborrowShared m address r = none ∧ release m address r = none := by
  simp [read, write, reborrowShared, release, missing]

theorem missing_place_refused (m : Memory α) (address : Nat) (r : Pointer) (value : α)
    (missing : locate m address r.place = none) :
    read m address r = none ∧ write m address r value = none ∧
      reborrowShared m address r = none ∧ release m address r = none :=
  missing_loan_refused m address r value (by simp [locateLoan, missing])

/-- Successful mutations at a target address preserve all other allocation slots.
Allocation also advances the global identity counter. -/
def PreservesElsewhere (m after : Memory α) (address : Nat) : Prop :=
  ∀ other, other ≠ address → after.atAddress other = m.atAddress other

theorem allocate_spec {m : Memory α} {address : Nat} {p : Place} {after : Memory α} {value : α}
    (ok : allocate m address value = some (p, after)) :
    m.atAddress address = none ∧
    p = ⟨address, m.nextId, 0⟩ ∧
    observe after address = some (MirBorrow14.fresh m.nextId value) ∧
    after.nextId = m.nextId + 1 ∧ PreservesElsewhere m after address := by
  cases old : m.atAddress address with
  | some a => simp [allocate, old] at ok
  | none =>
    simp [allocate, old] at ok
    obtain ⟨rfl, rfl⟩ := ok
    refine ⟨rfl, rfl, ?_, rfl, ?_⟩
    · simp [observe, store, project, MirBorrow14.fresh]
    · intro other different
      simp [store, different]

theorem free_spec {m after : Memory α} {address : Nat} {p : Place}
    (ok : free m address p = some after) :
    (∃ a, m.atAddress address = some a ∧ place address a = p ∧ a.stack = []) ∧
    after.atAddress address = none ∧ after.nextId = m.nextId ∧ PreservesElsewhere m after address := by
  cases found : locate m address p with
  | none => simp [free, found] at ok
  | some a =>
    by_cases unborrowed : a.stack = []
    · simp [free, found, unborrowed] at ok
      subst after
      obtain ⟨get, matching⟩ := locate_sound found
      exact ⟨⟨a, get, matching, unborrowed⟩, store_here .., rfl, fun _ h => store_elsewhere _ _ _ _ h⟩
    · simp [free, found, unborrowed] at ok

theorem write_spec {m after : Memory α} {address : Nat} {r : Pointer} {value : α}
    (ok : write m address r value = some after) :
    ∃ a, m.atAddress address = some a ∧ place address a = r.place ∧
      a.stack.head? = some r.loan ∧ r.loan.kind = .exclusive ∧ a.payload.isSome = true ∧
      after.atAddress address = some {a with payload := some value} ∧
      after.nextId = m.nextId ∧ PreservesElsewhere m after address := by
  cases found : locateLoan m address r with
  | none => simp [write, found] at ok
  | some a =>
    by_cases exclusive : r.loan.kind = .exclusive
    · cases payload : a.payload with
      | none => simp [write, found, exclusive, payload] at ok
      | some old =>
        simp [write, found, exclusive, payload] at ok
        subst after
        obtain ⟨get, matching, live⟩ := locateLoan_sound found
        exact ⟨a, get, matching, live, exclusive, by simp [payload], store_here .., rfl,
          fun _ h => store_elsewhere _ _ _ _ h⟩
    · simp [write, found, exclusive] at ok

/-- Running out of live loans permits reuse of the address, with a different identity
provided the allocator counter was ahead of the old allocation. -/
theorem reallocation_rejects_old_pointer {m freed after : Memory α} {p freshPlace : Place}
    {r : Pointer} {address : Nat} {a : Allocation α} {value : α}
    (old : r.place.id = a.id)
    (freshId : a.id < m.nextId) (released : free m address p = some freed)
    (reused : allocate freed address value = some (freshPlace, after)) :
    read after address r = none ∧ write after address r value = none ∧
      reborrowShared after address r = none ∧ release after address r = none := by
  obtain ⟨_, vacant, counter, _⟩ := free_spec released
  simp [allocate, vacant] at reused
  obtain ⟨_, rfl⟩ := reused
  apply missing_place_refused
  have different : (⟨address, freed.nextId, 0⟩ : Place) ≠ r.place := by
    intro same
    have idEq : freed.nextId = r.place.id := congrArg Place.id same
    omega
  simp [locate, store, place, different]

/-- Read through a shared child of the exclusive loan, then return that child
before updating the same allocation through the parent. -/
def scopedWrite (m : Memory α) (address : Nat) (p : Place) (value : α) :
    Option (α × Memory α) := do
  let (parent, borrowed) ← borrow m address p .exclusive
  let (child, suspended) ← reborrowShared borrowed address parent
  let old ← read suspended address child
  let resumed ← release suspended address child
  let updated ← write resumed address parent value
  let returned ← release updated address parent
  return (old, returned)

theorem store_overwrite (m : Memory α) (address : Nat) (first second : Option (Allocation α)) :
    store (store m address first) address second = store m address second := by
  unfold store
  congr 1
  funext j
  by_cases matchAddress : j = address <;> simp [matchAddress]

theorem scopedWrite_exact (m : Memory α) (address : Nat) (a : Allocation α) (old value : α)
    (found : m.atAddress address = some a) (unborrowed : a.stack = [])
    (initialized : a.payload = some old) :
    scopedWrite m address (place address a) value =
      some (old, store m address (some {a with nextLoan := a.nextLoan + 2, payload := some value, stack := []})) := by
  simp [scopedWrite, borrow, reborrowShared, read, release, write, locateLoan, locate,
    place, issue, push, found, unborrowed, initialized, store_overwrite, Nat.add_assoc]

theorem scopedWrite_frame {m after : Memory α} {address : Nat} {a : Allocation α} {old value : α}
    (found : m.atAddress address = some a) (unborrowed : a.stack = [])
    (initialized : a.payload = some old)
    (done : scopedWrite m address (place address a) value = some (old, after)) :
    after.atAddress address = some {a with nextLoan := a.nextLoan + 2, payload := some value, stack := []} ∧ after.nextId = m.nextId ∧ PreservesElsewhere m after address := by
  rw [scopedWrite_exact _ _ _ _ _ found unborrowed initialized] at done
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at done
  subst after
  exact ⟨store_here .., rfl, fun _ h => store_elsewhere _ _ _ _ h⟩

def identityAt (m : Memory α) (address : Nat) : Option Nat :=
  (m.atAddress address).map Allocation.id

/-- Live identities are unique across addresses and precede the allocator counter. -/
def IdsValid (m : Memory α) : Prop :=
  (∀ address id, identityAt m address = some id → id < m.nextId) ∧
  ∀ x y id, identityAt m x = some id → identityAt m y = some id → x = y

theorem empty_idsValid : IdsValid (empty : Memory α) := by
  simp [IdsValid, identityAt, empty]

theorem keep_idsValid {m after : Memory α} (before : IdsValid m)
    (counter : after.nextId = m.nextId)
    (inherited : ∀ address id, identityAt after address = some id → identityAt m address = some id) :
    IdsValid after := by
  refine ⟨fun address id live => ?_, fun x y id hx hy => before.2 x y id
    (inherited x id hx) (inherited y id hy)⟩
  rw [counter]
  exact before.1 address id (inherited address id live)

theorem store_idsValid {m : Memory α} (valid : IdsValid m) (address : Nat)
    (slot : Option (Allocation α))
    (identityKept : ∀ a, slot = some a → identityAt m address = some a.id) :
    IdsValid (store m address slot) := by
  apply keep_idsValid (after := store m address slot) valid rfl
  intro j id live
  by_cases same : j = address
  · subst j
    simp only [identityAt, store_here] at live
    cases written : slot with
    | none => simp [written] at live
    | some a =>
      simp [written] at live
      subst id
      exact identityKept a written
  · simpa [identityAt, same] using live

theorem allocate_idsValid {m after : Memory α} {address : Nat} {p : Place} {value : α}
    (valid : IdsValid m) (done : allocate m address value = some (p, after)) :
    IdsValid after := by
  cases vacancy : m.atAddress address with
  | some a => simp [allocate, vacancy] at done
  | none =>
    simp [allocate, vacancy] at done
    obtain ⟨_, rfl⟩ := done
    let freshAllocation : Allocation α := ⟨m.nextId, 0, 0, some value, []⟩
    let allocated := {store m address (some freshAllocation) with nextId := m.nextId + 1}
    change IdsValid allocated
    have here : identityAt allocated address = some m.nextId := by
      simp [identityAt, allocated, store, freshAllocation]
    have elsewhere : ∀ j, j ≠ address → identityAt allocated j = identityAt m j := by
      intro j other
      simp [identityAt, allocated, store, other]
    refine ⟨?_, ?_⟩
    · intro j id live
      by_cases same : j = address
      · subst j
        rw [here] at live
        simp at live
        subst id
        exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (valid.1 j id ((elsewhere j same) ▸ live))
    · intro x y id hx hy
      by_cases leftHere : x = address <;> by_cases rightHere : y = address
      · exact leftHere.trans rightHere.symm
      · subst x
        rw [here] at hx
        simp at hx
        subst id
        exact False.elim ((Nat.lt_irrefl _) (valid.1 y _ ((elsewhere y rightHere) ▸ hy)))
      · subst y
        rw [here] at hy
        simp at hy
        subst id
        exact False.elim ((Nat.lt_irrefl _) (valid.1 x _ ((elsewhere x leftHere) ▸ hx)))
      · exact valid.2 x y id ((elsewhere x leftHere) ▸ hx) ((elsewhere y rightHere) ▸ hy)

theorem free_idsValid {m after : Memory α} {address : Nat} {p : Place}
    (valid : IdsValid m) (done : free m address p = some after) : IdsValid after := by
  obtain ⟨_, vacancy, counter, footprint⟩ := free_spec done
  apply keep_idsValid valid counter
  intro j id live
  by_cases hit : j = address
  · subst j
    simp [identityAt, vacancy] at live
  · simpa [identityAt, footprint j hit] using live

theorem write_idsValid {m after : Memory α} {address : Nat} {r : Pointer} {value : α}
    (valid : IdsValid m) (done : write m address r value = some after) : IdsValid after := by
  obtain ⟨a, before, _, _, _, _, wrote, counter, footprint⟩ := write_spec done
  apply keep_idsValid valid counter
  intro j id live
  by_cases hit : j = address
  · subst j
    simpa [identityAt, before, wrote] using live
  · simpa [identityAt, footprint j hit] using live

theorem valid_reallocation_rejects_old_pointer {m freed after : Memory α}
    {p freshPlace : Place} {r : Pointer} {address : Nat} {value : α}
    (valid : IdsValid m) (owned : r.place = p)
    (released : free m address p = some freed)
    (reused : allocate freed address value = some (freshPlace, after)) :
    read after address r = none ∧ write after address r value = none ∧
      reborrowShared after address r = none ∧ release after address r = none := by
  obtain ⟨⟨a, found, matching, _⟩, _, _, _⟩ := free_spec released
  have old : r.place.id = a.id :=
    (congrArg Place.id (matching.trans owned.symm)).symm
  have earlier : a.id < m.nextId := valid.1 address a.id (by simp [identityAt, found])
  exact reallocation_rejects_old_pointer old earlier released reused

theorem existing_store_idsValid {m : Memory α} (valid : IdsValid m) {address : Nat}
    {old new : Allocation α} (found : m.atAddress address = some old) (sameId : new.id = old.id) :
    IdsValid (store m address (some new)) := by
  apply store_idsValid valid
  intro a same
  simp at same
  subst a
  simp [identityAt, found, sameId]

theorem borrow_idsValid {m after : Memory α} {address : Nat} {p : Place}
    {kind : Kind} {r : Pointer} (valid : IdsValid m)
    (done : borrow m address p kind = some (r, after)) : IdsValid after := by
  cases found : locate m address p with
  | none => simp [borrow, found] at done
  | some a =>
    simp [borrow, found] at done
    obtain ⟨_, _, rfl⟩ := done
    exact existing_store_idsValid valid (locate_sound found).1 rfl

theorem reborrow_idsValid {m after : Memory α} {address : Nat} {r child : Pointer}
    (valid : IdsValid m) (done : reborrowShared m address r = some (child, after)) :
    IdsValid after := by
  cases found : locateLoan m address r with
  | none => simp [reborrowShared, found] at done
  | some a =>
    simp [reborrowShared, found] at done
    obtain ⟨_, _, rfl⟩ := done
    exact existing_store_idsValid valid (locateLoan_sound found).1 rfl

theorem release_idsValid {m after : Memory α} {address : Nat} {r : Pointer}
    (valid : IdsValid m) (done : release m address r = some after) : IdsValid after := by
  cases found : locateLoan m address r with
  | none => simp [release, found] at done
  | some a =>
    simp [release, found] at done
    subst after
    exact existing_store_idsValid valid (locateLoan_sound found).1 rfl

theorem replace_idsValid {m after : Memory α} {address : Nat} {p newPlace : Place}
    {value : Option α} (valid : IdsValid m)
    (done : replace m address p value = some (newPlace, after)) : IdsValid after := by
  cases found : locate m address p with
  | none => simp [replace, found] at done
  | some a =>
    simp [replace, found] at done
    obtain ⟨_, _, rfl⟩ := done
    exact existing_store_idsValid valid (locate_sound found).1 rfl

theorem relocated_pointer_refused {m : Memory α} {source target : Nat} {r : Pointer}
    (valid : IdsValid m) (sourceLive : identityAt m source = some r.place.id)
    (different : source ≠ target) (value : α) :
    let relocated := {r with place := {r.place with address := target}}
    read m target relocated = none ∧ write m target relocated value = none ∧
      reborrowShared m target relocated = none ∧ release m target relocated = none := by
  dsimp
  apply missing_place_refused
  cases found : m.atAddress target with
  | none => simp [locate, found]
  | some a =>
    apply locate_rejects_foreign_id m target _ a found
    change r.place.id ≠ a.id
    intro same
    apply different
    exact valid.2 source target r.place.id sourceLive (by simp [identityAt, found, same])

theorem shared_child_lifecycle (m : Memory α) (address : Nat) (parent : Pointer) (a : Allocation α)
    (old value : α) (live : locateLoan m address parent = some a)
    (initialized : a.payload = some old) (valid : MirBorrow14.Valid (project a)) :
    let child := issue address a .shared
    let suspended := store m address (some (push a .shared))
    let resumed := store m address (some {a with nextLoan := a.nextLoan + 1})
    reborrowShared m address parent = some (child, suspended) ∧
    read suspended address parent = none ∧ write suspended address child value = none ∧
    read suspended address child = some old ∧ release suspended address child = some resumed ∧
    read resumed address parent = some old ∧ read resumed address child = none := by
  obtain ⟨found, matching, head⟩ := locateLoan_sound live
  have atTarget : parent.place.address = address := (congrArg Place.address matching).symm
  have current : MirBorrow14.active (project a) (projectRef parent) = true := by
    rw [locateLoan_eq _ _ _ _ found atTarget] at live
    split at live
    · assumption
    · contradiction
  have older := MirBorrow14.active_older (project a) (projectRef parent) valid current
  have different : (⟨a.nextLoan, .shared⟩ : Loan) ≠ parent.loan := by
    intro same
    have sameToken : a.nextLoan = parent.loan.token := congrArg Loan.token same
    change parent.loan.token < a.nextLoan at older
    omega
  change (⟨address, a.id, a.epoch⟩ : Place) = parent.place at matching
  simp [reborrowShared, found, initialized, read, write, release, locateLoan, locate, place,
    issue, push, store_overwrite, matching, head, different, Ne.symm different]

theorem replacement_rejects_old_pointer {m after : Memory α} {p newPlace : Place}
    {r : Pointer} {address : Nat} {value : Option α} (testValue : α)
    (old : r.place.epoch = p.epoch)
    (replaced : replace m address p value = some (newPlace, after)) :
    read after address r = none ∧ write after address r testValue = none ∧
      reborrowShared after address r = none ∧ release after address r = none := by
  cases found : locate m address p with
  | none => simp [replace, found] at replaced
  | some a =>
    simp [replace, found] at replaced
    obtain ⟨_, _, rfl⟩ := replaced
    have oldEpoch : p.epoch = a.epoch :=
      (congrArg Place.epoch (locate_sound found).2).symm
    apply missing_place_refused
    apply locate_rejects_stale_epoch
    · exact store_here ..
    · change r.place.epoch ≠ a.epoch + 1
      omega

end RegexRel.SourceMatch.Trust.NativeLoan14
