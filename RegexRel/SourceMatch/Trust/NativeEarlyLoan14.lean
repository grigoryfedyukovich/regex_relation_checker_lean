module

public import RegexRel.SourceMatch.Trust.NativeDomainOwners14
public import RegexRel.SourceMatch.Trust.NativeRetention14
public import RegexRel.SourceMatch.Trust.NativeFrameGuard14
public import RegexRel.SourceMatch.Trust.NativeRegistry14

/-! A shared loan spanning the singleton allocation of the dot caller.
The address-local swap is lifted to the actual byte constructor. In particular
the fresh owner number is computed in the live registry in either order. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeEarlyLoan14
open NativeDomainOwners14
open NativeLoan14 (Place Pointer borrow allocate)
open NativeNormalize14 (Memory view)
open MirIntervalBytes14 (Heap)
open NativeFrame14 (Stack setCell)
open NativeSetCall14 (Value)

theorem borrow_counter {m m' : Memory} {p : Place} {ptr : Pointer}
    (issued : borrow m p.address p .shared = some (ptr,m')) :
    m'.nextId = m.nextId := by
  unfold borrow at issued
  obtain ⟨a,_,issued⟩ := Option.bind_eq_some_iff.mp issued
  split at issued
  · cases issued
    rfl
  · contradiction

def allowed (s : State) (t : Storage) : Prop :=
  (t.data < 2^64 ∧ 0 < s.owners.nextId ∧ t.capacity = 1) ∧
  (VecPayload14.vacant s.bytes t.header 3 && VecPayload14.vacant s.bytes t.data t.capacity) = true

instance (s : State) (t : Storage) : Decidable (allowed s t) := by
  unfold allowed
  infer_instance

def construct (s : State) (t : Storage) (d p : Place) : Option Heap := do
  if h : t.data < 2^64 then
    let temp : NativeDomain14.Temp := ⟨p.id-1,⟨t.data,h⟩,view p⟩
    if apartFrom s d p = true ∧ NativeDomain14.valid s.bytes temp then
      NativeConstruct14.singleton s.bytes temp.owner temp.address temp.target
        RustCharsetAlphabet.newline
    else none
  else none

theorem make_eq (s : State) (t : Storage) (d : Place) :
    makeNewline s t d =
      (if allowed s t then do
        let (p,m) ← allocate s.owners t.header (t.region s)
        let out ← construct ⟨s.bytes,m⟩ t d p
        return (⟨out,m⟩,p)
      else none) := by
  unfold makeNewline allowed
  split
  · rename_i ok
    by_cases v : (VecPayload14.vacant s.bytes t.header 3 &&
        VecPayload14.vacant s.bytes t.data t.capacity) = true
    · cases h : allocate s.owners t.header (t.region s) with
      | none => simp [reserve,ok,h]
      | some a =>
        obtain ⟨p,m⟩ := a
        simp only [reserve, v, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp [h,ok,construct]
        split <;> rfl
    · have nv := Bool.eq_false_iff.mpr v
      simp only [reserve,nv,Bool.not_false,↓reduceIte,Bind.bind,Option.bind_none,
        Bool.false_eq_true,and_false]
  · rename_i bad
    simp [bad]

theorem construct_invariant {bytes : Heap} {m m' : Memory} {ptr : Pointer}
    {d : Place} (issued : borrow m d.address d .shared = some (ptr,m'))
    (t : Storage) (p : Place) :
    construct ⟨bytes,m'⟩ t d p = construct ⟨bytes,m⟩ t d p := by
  have same := (borrow_owner issued).2
  unfold construct
  split <;> simp only [apartFrom,State.slot,same]
  rfl

abbrev Handoff := Pointer × State × Place

def early (s : State) (t : Storage) (d : Place) : Option Handoff := do
  let (l,m) ← borrow s.owners d.address d .shared
  let (after,p) ← makeNewline ⟨s.bytes,m⟩ t d
  return (l,after,p)

def late (s : State) (t : Storage) (d : Place) : Option Handoff := do
  let (after,p) ← makeNewline s t d
  let (l,m) ← borrow after.owners d.address d .shared
  return (l,⟨after.bytes,m⟩,p)

def finishNew (s : State) (t : Storage) (d : Place) (args : Pointer × Place × Memory) :
    Option Handoff := do
  let (l,p,m) := args
  let bytes ← construct ⟨s.bytes,m⟩ t d p
  return (l,⟨bytes,m⟩,p)

theorem early_eq (s : State) (t : Storage) (d : Place) :
    early s t d =
      (if allowed s t then
        (do
          let (l,m) ← borrow s.owners d.address d .shared
          let (p,m') ← allocate m t.header (t.region s)
          pure (l,p,m')).bind (finishNew s t d)
      else none) := by
  cases h : borrow s.owners d.address d .shared with
  | none => simp [early,h]
  | some pair =>
    obtain ⟨l,m⟩ := pair
    have counter := borrow_counter h
    have same : allowed ⟨s.bytes,m⟩ t = allowed s t := by simp [allowed,counter]
    have reg : t.region ⟨s.bytes,m⟩ = t.region s := by simp [Storage.region,counter]
    by_cases ok : allowed s t
    · cases a : allocate m t.header (t.region s) with
      | none => simp [early,h,make_eq,same,ok,reg,a]
      | some pair =>
        obtain ⟨p,m'⟩ := pair
        cases b : construct ⟨s.bytes,m'⟩ t d p <;>
          simp [early,h,make_eq,same,ok,reg,a,finishNew,b]
    · simp [early,h,make_eq,same,ok]

theorem late_eq (s : State) (t : Storage) (d : Place) :
    late s t d =
      (if allowed s t then
        (do
          let (p,m) ← allocate s.owners t.header (t.region s)
          let (l,m') ← borrow m d.address d .shared
          pure (l,p,m')).bind (finishNew s t d)
      else none) := by
  by_cases ok : allowed s t
  · cases a : allocate s.owners t.header (t.region s) with
    | none => simp [late,make_eq,ok,a]
    | some pair =>
      obtain ⟨p,m⟩ := pair
      cases h : borrow m d.address d .shared with
      | none =>
        cases b : construct ⟨s.bytes,m⟩ t d p <;> simp [late,make_eq,ok,a,h,b]
      | some pair =>
        obtain ⟨l,m'⟩ := pair
        cases b : construct ⟨s.bytes,m⟩ t d p <;>
          simp [late,make_eq,ok,a,h,finishNew,construct_invariant h,b]
  · simp [late,make_eq,ok]

theorem commute (s : State) (t : Storage) (d : Place)
    (occupied : s.owners.atAddress d.address ≠ none) :
    early s t d = late s t d := by
  by_cases conflict : d.address = t.header
  · have bad : allocate s.owners t.header (t.region s) = none := by
      simp [allocate,← conflict,occupied]
    rw [early_eq,late_eq]
    cases h : borrow s.owners d.address d .shared with
    | none => simp [bad]
    | some pair =>
      obtain ⟨l,m⟩ := pair
      have blocked : allocate m t.header (t.region s) = none := by
        unfold borrow at h
        obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h
          simp [allocate, NativeLoan14.store,conflict]
        · contradiction
      simp [blocked,bad]
  · rw [early_eq,late_eq,NativeRetention14.borrow_allocate_run_commute s.owners conflict]

end RegexRel.SourceMatch.Trust.NativeEarlyLoan14
