module

public import RegexRel.SourceMatch.Trust.NativeDomainOwners14
public import RegexRel.SourceMatch.Trust.NativeSortLoop14

/-! Transport an address-local update through the native reservation and
normalization operations. Their fresh handles and entire byte heaps agree. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeBorrowAcross14

open NativeLoan14 (Allocation Memory Place Pointer allocate borrow free locate push store)
open NativeDomainOwners14 (State Storage reserve)
open MirBorrow14 (Kind)

theorem store_commute (m : Memory α) {address other : Nat}
    (different : address ≠ other) (here there : Option (Allocation α)) :
    store (store m address here) other there = store (store m other there) address here := by
  unfold store
  congr 1
  funext j
  by_cases hit : j = address
  · subst j
    simp [different]
  · simp [hit]

theorem locate_store_other (m : Memory α) {address other : Nat}
    (different : other ≠ address) (p : Place) (slot : Option (Allocation α)) :
    locate (store m address slot) other p = locate m other p := by
  simp only [locate, NativeLoan14.store_elsewhere _ _ _ _ different]

theorem borrow_slot {m after : Memory α} {p : Place} {ptr : Pointer} {kind : Kind}
    (issued : borrow m p.address p kind = some (ptr,after)) :
    ∃ a, locate m p.address p = some a ∧
      ptr = NativeLoan14.issue p.address a kind ∧ after = store m p.address (some (push a kind)) := by
  unfold borrow at issued
  obtain ⟨a,found,issued⟩ := Option.bind_eq_some_iff.mp issued
  split at issued
  · cases issued
    exact ⟨a,found,rfl,rfl⟩
  · contradiction

theorem borrow_transfer {m borrowed after : Memory α} {p : Place} {ptr : Pointer}
    {kind : Kind} {slot : Option (Allocation α)}
    (issued : borrow m p.address p kind = some (ptr,borrowed))
    (stored : borrowed = store m p.address slot)
    (same : after.atAddress p.address = m.atAddress p.address) :
    borrow after p.address p kind = some (ptr,store after p.address slot) := by
  obtain ⟨a,found,rfl,updated⟩ := borrow_slot issued
  have pushed : slot = some (push a kind) := by
    have equal := congrArg (fun x : Memory α => x.atAddress p.address) (stored.symm.trans updated)
    simpa using equal
  have lookup : locate after p.address p = some a := by simpa [locate,same] using found
  have enabled : a.stack = [] ∧ a.payload ≠ none := by
    simpa [borrow,found,updated] using issued
  simp [borrow,lookup,pushed,enabled]

theorem allocate_store_other (m : Memory α) {address other : Nat}
    (different : address ≠ other) (slot : Option (Allocation α)) (value : α) :
    allocate (store m address slot) other value =
      (allocate m other value).map (fun (p,m') => (p,store m' address slot)) := by
  have lookup := NativeLoan14.store_elsewhere m address other slot different.symm
  cases found : m.atAddress other with
  | none =>
    simp only [allocate,lookup,found,Option.isSome_none,Bool.false_eq_true,ite_false]
    let fresh : Allocation α := ⟨m.nextId,0,0,some value,[]⟩
    change some (NativeLoan14.place other fresh,
        {store (store m address slot) other (some fresh) with nextId := m.nextId + 1}) =
      some (NativeLoan14.place other fresh,
        {store (store m other (some fresh)) address slot with nextId := m.nextId + 1})
    rw [store_commute m different]
  | some a => simp [allocate,lookup,found]

theorem free_store_other (m : Memory α) {address other : Nat}
    (different : address ≠ other) (p : Place) (slot : Option (Allocation α)) :
    free (store m address slot) other p =
      (free m other p).map (fun after => store after address slot) := by
  simp only [free, locate_store_other m (Ne.symm different), Bind.bind, Option.map_bind]
  congr 1
  funext a
  by_cases h : a.stack = [] <;> simp [h,store_commute m different]

def patch (s : State) (address : Nat) (slot : Option (Allocation NativeSet14.Region)) : State :=
  ⟨s.bytes,store s.owners address slot⟩

theorem reserve_patch (s : State) (t : Storage) {address : Nat}
    (different : address ≠ t.header) (slot : Option (Allocation NativeSet14.Region)) :
    reserve (patch s address slot) t =
      (reserve s t).map (fun (p,s') => (p,patch s' address slot)) := by
  have bytes : (patch s address slot).bytes = s.bytes := rfl
  have owners : (patch s address slot).owners = store s.owners address slot := rfl
  have region : t.region (patch s address slot) = t.region s := rfl
  simp only [reserve,bytes,owners,region]
  split
  · rfl
  · simp only [allocate_store_other s.owners different,Bind.bind, Option.bind_map,
      Option.map_bind, Function.comp_apply]
    rfl

theorem reserve_vacant {s t p after} (ran : reserve s t = some (p,after)) :
    s.owners.atAddress t.header = none := by
  unfold reserve at ran
  split at ran
  · contradiction
  · simp only [Pure.pure,Bind.bind] at ran
    obtain ⟨⟨q,m⟩,allocated,_⟩ := Option.bind_eq_some_iff.mp ran
    exact (NativeLoan14.allocate_spec allocated).1

theorem reserve_patch_live (s : State) (t : Storage) {address : Nat}
    {a : Allocation NativeSet14.Region} (present : s.owners.atAddress address = some a)
    (kind : Kind) :
    reserve (patch s address (some (push a kind))) t =
      (reserve s t).map (fun (p,s') => (p,patch s' address (some (push a kind)))) := by
  by_cases different : address ≠ t.header
  · exact reserve_patch s t different _
  · have same : t.header = address := (not_ne_iff.mp different).symm
    have blocked {state : State} (occupied : state.owners.atAddress t.header ≠ none) :
        reserve state t = none := by
      simp only [reserve,Bind.bind]
      split
      · rfl
      · cases found : state.owners.atAddress t.header with
        | none => contradiction
        | some b => simp [allocate,found]
    rw [blocked (by simp [same,patch]),blocked (by simp [same,present])]
    rfl

theorem slot_patch_push (s : State) {address : Nat} {a : Allocation NativeSet14.Region}
    (present : s.owners.atAddress address = some a) (kind : Kind)
    (p : Place) :
    (patch s address (some (push a kind))).slot p = s.slot p := by
  by_cases hit : p.address = address
  · simp [State.slot,NativeNormalize14.registered,locate,patch,hit,present,NativeLoan14.place,push]
    split <;> rfl
  · apply NativeDomainOwners14.slot_congr
    exact NativeLoan14.store_elsewhere _ _ _ _ hit

theorem apartFrom_patch_push (s : State) {address : Nat} {a : Allocation NativeSet14.Region}
    (present : s.owners.atAddress address = some a) (kind : Kind) (p q : Place) :
    NativeDomainOwners14.apartFrom (patch s address (some (push a kind))) p q =
      NativeDomainOwners14.apartFrom s p q := by
  simp only [NativeDomainOwners14.apartFrom,slot_patch_push s present kind]

theorem sortLoop_store_other {m : NativeNormalize14.Memory} {address : Nat}
    {src dst : Place} (srcAway : address ≠ src.address) (dstAway : address ≠ dst.address)
    (slot : Option (Allocation NativeSet14.Region)) (bytes : MirIntervalBytes14.Heap) :
    NativeSortLoop14.run bytes (store m address slot) src dst =
      (NativeSortLoop14.run bytes m src dst).map
        (fun (out,after) => (out,store after address slot)) := by
  simp only [NativeSortLoop14.run,locate_store_other m srcAway.symm,
    locate_store_other m dstAway.symm,free_store_other m srcAway,Bind.bind,
    Option.map_bind,Function.comp_apply]
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext sr
  congr 1
  funext dr
  split
  · simp only [Option.map_bind,Function.comp_apply,Option.bind_map]
    rfl
  · rfl

end RegexRel.SourceMatch.Trust.NativeBorrowAcross14
