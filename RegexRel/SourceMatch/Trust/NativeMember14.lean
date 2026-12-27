module

public import RegexRel.SourceMatch.Trust.NativeSet14
public import RegexRel.SourceMatch.Trust.NativeLoan14
public import RegexRel.SourceMatch.Trust.MirLookupAdmission14

/-! Byte-backed receiver calls for the pinned CharSet accessors. The
receiver's actual shared children control byte access. The partition call
reads the slice and executes the captured predicate, then a separate child
indexes the same vector on the nonzero path. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeMember14

open NativeLoan14 (Allocation Place Pointer locateLoan issue push store reborrowShared release)
open NativeSet14 (Region View)
open MirIntervalBytes14 (Heap readInterval)
open MirNormalization14 (WordInterval project)
open MirInterval14 (U32 scalarWord)

abbrev Memory := NativeLoan14.Memory Region

structure Slice where
  child : Pointer
  deriving DecidableEq, Repr

def view (r : Pointer) : View := ⟨r.place.address, r.place.id, r.place.epoch⟩

def loadField (bytes : Heap) (m : Memory) (address : Nat) (s : Slice) :
    Option (Region × List WordInterval) := do
  if s.child.loan.kind ≠ .shared then none else
    let r ← NativeLoan14.read m address s.child
    let xs ← NativeSet14.read bytes r (view s.child)
    return (r, xs)

def readSlice (bytes : Heap) (m : Memory) (address : Nat) (s : Slice) :
    Option (List WordInterval) :=
  (loadField bytes m address s).map Prod.snd

def closeSlice (m : Memory) (address : Nat) (s : Slice) : Option Memory :=
  if s.child.loan.kind ≠ .shared then none else release m address s.child

def intervals (bytes : Heap) (m : Memory) (address : Nat) (parent : Pointer) :
    Option (Slice × Memory) := do
  let (child, locked) ← reborrowShared m address parent
  let s := Slice.mk child
  let _ ← loadField bytes locked address s
  return (s, locked)

def withField (bytes : Heap) (m : Memory) (address : Nat) (parent : Pointer)
    (run : Region → List WordInterval → Option α) : Option (α × Memory) := do
  let (child, locked) ← reborrowShared m address parent
  let s := Slice.mk child
  let (r, xs) ← loadField bytes locked address s
  let x ← run r xs
  let resumed ← closeSlice locked address s
  return (x, resumed)

def isEmpty (bytes : Heap) (m : Memory) (address : Nat) (parent : Pointer) :
    Option (Bool × Memory) :=
  withField bytes m address parent fun _ xs => some xs.isEmpty

def indexUpper (bytes : Heap) (r : Region) (xs : List WordInterval) (i : Nat) :
    Option U32 := do
  let _ ← xs[i]?
  let item ← readInterval bytes (r.data + 8*i)
  return item.hi

def contains (bytes : Heap) (m : Memory) (address : Nat) (parent : Pointer) (c : Scalar) :
    Option (Bool × Memory) := do
  let f := MirLookup14.entry c (NativeLoan14.projectRef parent)
  let (n, resumed) ← withField bytes m address parent fun _ xs => MirLookup14.partitionWord f xs
  if n.val = 0 then return (false, resumed)
  else
    let .word w ← f 3 | none
    withField bytes resumed address parent fun r xs =>
      (indexUpper bytes r xs (n.val-1)).map fun hi => decide (hi.val ≥ w.val)

def resumed (m : Memory) (address : Nat) (a : Allocation Region) (count : Nat) : Memory :=
  store m address (some {a with nextLoan := a.nextLoan + count})

private theorem child_view {m : Memory} {address} {parent : Pointer} {a : Allocation Region}
    (live : locateLoan m address parent = some a) :
    view (issue address a .shared) = view parent := by
  have same := (NativeLoan14.locateLoan_sound live).2.1
  simp only [view, issue, same]

private theorem field_steps {bytes : Heap} {m : Memory} {address} {parent : Pointer}
    {a : Allocation Region} {r : Region} {xs : List WordInterval}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some r)
    (decoded : NativeSet14.read bytes r (view parent) = some xs) :
    let child := issue address a .shared
    let locked := store m address (some (push a .shared))
    reborrowShared m address parent = some (child, locked) ∧
      loadField bytes locked address ⟨child⟩ = some (r, xs) ∧
      closeSlice locked address ⟨child⟩ = some (resumed m address a 1) := by
  dsimp only
  have childRead : NativeLoan14.read (store m address (some (push a .shared))) address
      (issue address a .shared) = some r := by
    simp [NativeLoan14.read, locateLoan, NativeLoan14.locate, NativeLoan14.place, issue,
      push, initialized]
  refine ⟨by simp [reborrowShared, live, initialized], ?_, ?_⟩
  · simp [loadField, childRead, child_view live, decoded,
      show (issue address a .shared).loan.kind = .shared from rfl]
  · simp [closeSlice, release, locateLoan, NativeLoan14.locate, NativeLoan14.place, issue,
      push, resumed, NativeLoan14.store_overwrite]

theorem intervals_exact {bytes : Heap} {m : Memory} {address} {parent : Pointer}
    {a : Allocation Region} {r : Region} {xs : List WordInterval}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some r)
    (decoded : NativeSet14.read bytes r (view parent) = some xs) :
    let s := Slice.mk (issue address a .shared)
    let locked := store m address (some (push a .shared))
    intervals bytes m address parent = some (s, locked) ∧
      readSlice bytes locked address s = some xs ∧
      closeSlice locked address s = some (resumed m address a 1) := by
  obtain ⟨borrowed, loaded, closed⟩ := field_steps live initialized decoded
  exact ⟨by simp [intervals, borrowed, loaded], by simp [readSlice, loaded], closed⟩

theorem withField_exact {bytes : Heap} {m : Memory} {address} {parent : Pointer}
    {a : Allocation Region} {r : Region} {xs : List WordInterval}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some r)
    (decoded : NativeSet14.read bytes r (view parent) = some xs)
    (run : Region → List WordInterval → Option α) :
    withField bytes m address parent run =
      (run r xs).map fun x => (x, resumed m address a 1) := by
  obtain ⟨borrowed, loaded, closed⟩ := field_steps live initialized decoded
  cases result : run r xs <;> simp [withField, borrowed, loaded, closed, result]

theorem isEmpty_exact {bytes : Heap} {m : Memory} {address} {parent : Pointer}
    {a : Allocation Region} {r : Region} {xs : List WordInterval}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some r)
    (decoded : NativeSet14.read bytes r (view parent) = some xs) :
    isEmpty bytes m address parent = some (xs.isEmpty, resumed m address a 1) :=
  withField_exact live initialized decoded _

theorem lifecycle (bytes : Heap) {m : Memory} {address} {parent : Pointer}
    {a : Allocation Region} {r : Region}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some r)
    (valid : MirBorrow14.Valid (NativeLoan14.project a)) :
    let s := Slice.mk (issue address a .shared)
    let locked := store m address (some (push a .shared))
    NativeLoan14.read locked address parent = none ∧
      (∀ value, NativeLoan14.write locked address s.child value = none) ∧
      NativeLoan14.read (resumed m address a 1) address parent = some r ∧
      readSlice bytes (resumed m address a 1) address s = none := by
  obtain ⟨_, suspended, _, _, _, restored, spent⟩ :=
    NativeLoan14.shared_child_lifecycle m address parent a r r live initialized valid
  refine ⟨suspended, ?_, restored, ?_⟩
  · intro value
    simp [NativeLoan14.write, issue]
  · simp [readSlice, loadField, spent, resumed,
      show (issue address a .shared).loan.kind = .shared from rfl]

theorem indexUpper_exact {bytes : Heap} {r : Region} {p : View} {xs : List WordInterval}
    (decoded : NativeSet14.read bytes r p = some xs) (i : Nat) :
    indexUpper bytes r xs i = xs[i]?.map WordInterval.hi := by
  cases hit : xs[i]? with
  | none => simp [indexUpper, hit]
  | some x => simp [indexUpper, hit, NativeSet14.item decoded hit]

private theorem restored_live {m : Memory} {address} {parent : Pointer} {a : Allocation Region}
    (live : locateLoan m address parent = some a) (n : Nat) :
    locateLoan (resumed m address a n) address parent = some {a with nextLoan := a.nextLoan + n} := by
  obtain ⟨_, target, top⟩ := NativeLoan14.locateLoan_sound live
  change (⟨address, a.id, a.epoch⟩ : Place) = parent.place at target
  simp [resumed, locateLoan, NativeLoan14.locate, NativeLoan14.place, target, top]

private theorem finish_index (bytes : Heap) {r : Region} {p : View} {xs : List WordInterval}
    (decoded : NativeSet14.read bytes r p = some xs) (c : Scalar) (n : MirLookup14.Usize)
    (nonzero : n.val ≠ 0) :
    (indexUpper bytes r xs (n.val - 1)).map (fun hi => decide (hi.val ≥ (scalarWord c).val)) =
      MirLookup14.finish xs (scalarWord c) n := by
  rw [indexUpper_exact decoded]
  cases hit : xs[n.val-1]? <;> simp [MirLookup14.finish, nonzero, hit]

theorem contains_exact {bytes : Heap} {m : Memory} {address} {parent : Pointer}
    {a : Allocation Region} {r : Region} {xs : List WordInterval} (c : Scalar)
    (live : locateLoan m address parent = some a) (initialized : a.payload = some r)
    (decoded : NativeSet14.read bytes r (view parent) = some xs) :
    contains bytes m address parent c =
      some (RustIntervals.test (xs.map project) c,
        resumed m address a (if RustIntervals.partitionPoint (xs.map project) c.val = 0 then 1 else 2)) := by
  have width : xs.length < 2^64 := by
    have := NativeSet14.width decoded
    omega
  obtain ⟨n, partitioned, index⟩ := MirLookup14.partition_word_exact c
    (NativeLoan14.projectRef parent) xs width
  have within := RustIntervals.partitionPoint_le (xs.map project) c.val
  rw [List.length_map, ← index] at within
  have captured : MirLookup14.entry c (NativeLoan14.projectRef parent) 3 =
      some (.word (scalarWord c)) := by simp [MirLookup14.entry]
  have finish : MirLookup14.finish xs (scalarWord c) n =
      some (RustIntervals.test (xs.map project) c) := by
    rw [MirLookup14.finish_exact xs _ n within, index]
    exact congrArg some (RustIntervals.containsByIndex_eq (xs.map project) c.val)
  have first := withField_exact live initialized decoded
    (fun _ ys => MirLookup14.partitionWord (MirLookup14.entry c (NativeLoan14.projectRef parent)) ys)
  rw [partitioned] at first
  simp only [contains, first, Option.map_some, ← index]
  change (if n.val = 0 then some (false, resumed m address a 1) else
    (MirLookup14.entry c (NativeLoan14.projectRef parent) 3).bind fun value =>
      match value with
      | .word w => withField bytes (resumed m address a 1) address parent fun r xs =>
          (indexUpper bytes r xs (n.val-1)).map fun hi => decide (hi.val ≥ w.val)
      | _ => none) = _
  by_cases zero : n.val = 0
  · have out : RustIntervals.test (xs.map project) c = false :=
      Option.some.inj (finish.symm.trans (by simp [MirLookup14.finish, zero]))
    rw [ite_eq_left zero, ite_eq_left zero, out]
  · rw [ite_eq_right zero, ite_eq_right zero, captured]
    change (withField bytes (resumed m address a 1) address parent fun r xs =>
      (indexUpper bytes r xs (n.val-1)).map fun hi => decide (hi.val ≥ (scalarWord c).val)) = _
    rw [withField_exact (restored_live live 1) initialized decoded,
      finish_index bytes decoded c n zero, finish]
    simp [resumed, NativeLoan14.store_overwrite, Nat.add_assoc]

theorem inactive_refused (bytes : Heap) {m : Memory} {address} {parent : Pointer}
    (inactive : locateLoan m address parent = none) (c : Scalar) :
    intervals bytes m address parent = none ∧
      isEmpty bytes m address parent = none ∧ contains bytes m address parent c = none := by
  simp [intervals, isEmpty, contains, withField, reborrowShared, inactive]

theorem undecodable_refused {bytes : Heap} {m : Memory} {address} {parent : Pointer}
    {a : Allocation Region} {r : Region} (c : Scalar)
    (live : locateLoan m address parent = some a) (initialized : a.payload = some r)
    (bad : NativeSet14.read bytes r (view parent) = none) :
    intervals bytes m address parent = none ∧
      isEmpty bytes m address parent = none ∧ contains bytes m address parent c = none := by
  have borrowed : reborrowShared m address parent =
      some (issue address a .shared, store m address (some (push a .shared))) := by
    simp [reborrowShared, live, initialized]
  have childRead : NativeLoan14.read (store m address (some (push a .shared))) address
      (issue address a .shared) = some r := by
    simp [NativeLoan14.read, locateLoan, NativeLoan14.locate, NativeLoan14.place, issue,
      push, initialized]
  have failed : loadField bytes (store m address (some (push a .shared))) address
      ⟨issue address a .shared⟩ = none := by
    simp [loadField, childRead, child_view live, bad,
      show (issue address a .shared).loan.kind = .shared from rfl]
  simp [intervals, isEmpty, contains, withField, borrowed, failed]

structure Image (rows : List String) where
  lookup : MirLookupAdmission14.Image rows
  sliceBound : PublicPin.Bound PublicPin.pin29936 rows
  emptyBound : PublicPin.Bound PublicPin.pin30805 rows

def load (rows : List String) : Option (Image rows) := do
  let lookup ← MirLookupAdmission14.load rows
  if accepted : PublicPin.pin29936.check rows = true ∧ PublicPin.pin30805.check rows = true then
    return ⟨lookup, PublicPin.Body.check_iff.mp accepted.1, PublicPin.Body.check_iff.mp accepted.2⟩
  else none

theorem Image.intervals_execution (im : Image rows) {bytes : Heap} {m : Memory} {address}
    {parent : Pointer} {a : Allocation Region} {r : Region} {xs : List WordInterval}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some r)
    (decoded : NativeSet14.read bytes r (view parent) = some xs) :
    let s := Slice.mk (issue address a .shared)
    let locked := store m address (some (push a .shared))
    PublicPin.Bound PublicPin.pin29936 rows ∧
      intervals bytes m address parent = some (s, locked) ∧
      readSlice bytes locked address s = some xs ∧
      closeSlice locked address s = some (resumed m address a 1) :=
  ⟨im.sliceBound, intervals_exact live initialized decoded⟩

theorem Image.isEmpty_execution (im : Image rows) {bytes : Heap} {m : Memory} {address}
    {parent : Pointer} {a : Allocation Region} {r : Region} {xs : List WordInterval}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some r)
    (decoded : NativeSet14.read bytes r (view parent) = some xs) :
    PublicPin.Bound PublicPin.pin30805 rows ∧
      isEmpty bytes m address parent = some (xs.isEmpty, resumed m address a 1) :=
  ⟨im.emptyBound, isEmpty_exact live initialized decoded⟩

theorem Image.membership (im : Image rows) {bytes : Heap} {m : Memory} {address}
    {parent : Pointer} {a : Allocation Region} {r : Region} {xs : List WordInterval} (c : Scalar)
    (live : locateLoan m address parent = some a) (initialized : a.payload = some r)
    (decoded : NativeSet14.read bytes r (view parent) = some xs)
    (norm : RustIntervals.Normalized (xs.map project)) :
    MirCursorAdmission14.BoundTemplate rows MirLookupAdmission14.lookup ∧
      MirCursorAdmission14.BoundTemplate rows MirLookupAdmission14.callback ∧
      ((contains bytes m address parent c).map Prod.fst = some true ↔
        ∃ i ∈ xs.map project, i.contains c = true) := by
  refine ⟨im.lookup.bound _ (by simp [MirLookupAdmission14.templates]),
    im.lookup.bound _ (by simp [MirLookupAdmission14.templates]), ?_⟩
  rw [contains_exact c live initialized decoded, Option.map_some, Option.some.injEq]
  exact RustIntervals.test_normalized_iff _ _ norm

end RegexRel.SourceMatch.Trust.NativeMember14
