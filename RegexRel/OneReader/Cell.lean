import RegexRel.OneReader.LinkedBodies
import Init.Data.String.Lemmas

/-! Shared RefCell borrows in the oriented-backend selection accessor. The
store retains each guard until its drop terminator runs. A dereference
returned by the contract points into that guard, so it stops resolving when
the runner retires the guard. This fragment does not create mutable borrows. -/
namespace RegexRel.OneReader.Cell

open LinkedBodies (Capture)

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
set_option cbv.maxSteps 2000000

/-- `shared n` represents one plus `n` readers. An exclusive state can be
recognized as input, but the services below never create it. -/
inductive Access where
  | free
  | shared (otherReaders : Nat)
  | exclusive
  deriving DecidableEq, Repr

inductive Operation where
  | borrow
  | dereference
  | dropGuard
  | borrowMut
  deriving DecidableEq, Repr

def advance : Operation → Access → Option Access
  | .borrow, .free => some (.shared 0)
  | .borrow, .shared n => some (.shared (n + 1))
  | .dereference, .shared n => some (.shared n)
  | .dropGuard, .shared 0 => some .free
  | .dropGuard, .shared (n + 1) => some (.shared n)
  | _, _ => none

def trace : List Operation → Access → Option Access
  | [], state => some state
  | operation :: rest, state => (advance operation state).bind (trace rest)

private theorem advance_no_exclusive (op : Operation) (start stop : Access)
    (step : advance op start = some stop) : stop ≠ .exclusive := by
  cases op <;> cases start <;> cases stop <;> simp_all [advance]
  rename_i n
  cases n <;> simp_all

/-- Every successful sequence starting in a newly constructed cell remains free or shared. -/
theorem trace_no_exclusive (operations : List Operation) (out : Access)
    (accepted : trace operations .free = some out) : out ≠ .exclusive := by
  suffices invariant : ∀ start, start ≠ .exclusive →
      trace operations start = some out → out ≠ .exclusive by
    exact invariant .free (by decide) accepted
  clear accepted
  induction operations with
  | nil => intro start live result; simpa [trace, ← Option.some.inj result] using live
  | cons op rest ih =>
    intro start live result
    simp only [trace, Option.bind_eq_some_iff] at result
    obtain ⟨next, step, tail⟩ := result
    exact ih next (advance_no_exclusive op start next step) tail

private def encodeAccess : Access → Val
  | .free => .node "Free" []
  | .shared n => .node "Shared" [.nat n]
  | .exclusive => .node "Exclusive" []

private def decodeAccess : Val → Option Access
  | .node "Free" [] => some .free
  | .node "Shared" [.nat n] => some (.shared n)
  | .node "Exclusive" [] => some .exclusive
  | _ => none

def cell (a : Access) (v : Val) : Val := .node "RefCell" [encodeAccess a, v]

def selection : Option Val → Val
  | .none => .node "None" []
  | .some v => .node "Some" [v]

private def guardValue (cellRef v : Val) : Val := .node "SharedGuard" [cellRef, v]

private def readRef (s : Store) : Val → Option Val
  | .ref root path => sub (s root) path
  | _ => none

private def writeRef (s : Store) (v : Val) : Val → Option Store
  | .ref root path => (put v (s root) path).map (s.set root)
  | _ => none

private def readCell (s : Store) (p : Val) : Option (Access × Val) := do
  let .node "RefCell" [access, value] ← readRef s p | none
  return (← decodeAccess access, value)

private def readGuard (s : Store) (g : Val) : Option Val := do
  let .ref root fields := g | none
  let .node "SharedGuard" [p, _] ← readRef s g | none
  let (access, _) ← readCell s p
  let _ ← advance .dereference access
  return .ref root (fields ++ [1])

def newName := "RefCell::<std::option::Option<OrientationSelection>>::new"
def borrowName := "RefCell::<std::option::Option<OrientationSelection>>::borrow"
def borrowMutName := "RefCell::<std::option::Option<OrientationSelection>>::borrow_mut"
def derefName := "<Ref<'_, std::option::Option<OrientationSelection>> as Deref>::deref"
def cloneName := "<std::option::Option<OrientationSelection> as Clone>::clone"

/-- The selection clone copies its logical option. The shared guard owns the
read-only value for the duration of this borrow and cannot outlive its cell. -/
def service (name : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  if name = newName then
    match args with
    | [v] => some (cell .free v, s)
    | _ => none
  else if name = borrowName then
    match args with
    | [p] => do
      let (access, v) ← readCell s p
      let shared ← advance .borrow access
      return (guardValue p v, ← writeRef s (cell shared v) p)
    | _ => none
  else if name = derefName then
    match args with
    | [g] => (readGuard s g).map (·, s)
    | _ => none
  else if name = cloneName then
    match args with
    | [p] =>
      match readRef s p with
      | some (.node "None" []) => some (selection none, s)
      | some (.node "Some" [v]) => some (selection (some v), s)
      | _ => none
    | _ => none
  else if name = "@drop" then
    match args with
    | [.ref _ _, .node "SharedGuard" [p, _]] => do
      let (access, v) ← readCell s p
      let after ← advance .dropGuard access
      return (.node "()" [], ← writeRef s (cell after v) p)
    | _ => none
  else none

def world : World := ⟨fun _ => 0, fun _ => none, service⟩

theorem mutable_borrow_refused (args : List Val) (s : Store) :
    service borrowMutName args s = none := by
  rfl

theorem released_guard_cannot_drop (s : Store) (n : Nat) (released : s 4 = .released) :
    (End.drop ⟨4, []⟩ n).next world s = none := by
  simp [End.next, dropArgs, locate, sub, released, world, service, newName, borrowName,
    derefName, cloneName]

def newCapture : Capture :=
  ⟨7247, 7254,
    "fn analysis::<impl at src/analysis.rs:398:1: 398:29>::new(_1: &dyn RelationBackend, _2: Orientation) -> OrientedBackend<'_> {",
    [(["_4 = std::option::Option::<OrientationSelection>::None;"],
      "_3 = RefCell::<std::option::Option<OrientationSelection>>::new(move _4) -> [return: bb1, unwind unreachable];"),
     (["_0 = OrientedBackend::<'_> { inner: copy _1, orientation: copy _2, selection: move _3 };"],
      "return;")]⟩

def selectionCapture : Capture :=
  ⟨8672, 8680,
    "fn analysis::<impl at src/analysis.rs:661:1: 661:45>::orientation_selection(_1: &OrientedBackend<'_>) -> std::option::Option<OrientationSelection> {",
    [(["_5 = &((*_1).2: std::cell::RefCell<std::option::Option<report::OrientationSelection>>);"],
      "_4 = RefCell::<std::option::Option<OrientationSelection>>::borrow(move _5) -> [return: bb1, unwind unreachable];"),
     (["_3 = &_4;"],
      "_2 = <Ref<'_, std::option::Option<OrientationSelection>> as Deref>::deref(move _3) -> [return: bb2, unwind unreachable];"),
     ([],
      "_0 = <std::option::Option<OrientationSelection> as Clone>::clone(copy _2) -> [return: bb3, unwind unreachable];"),
     ([], "drop(_4) -> [return: bb4, unwind unreachable];"),
     ([], "return;")]⟩

private def localArg (n : Nat) : Arg := .at ⟨n, []⟩

def backendValue (inner orientation : Val) (a : Access) (choice : Option Val) : Val :=
  .node "OrientedBackend" [inner, orientation, cell a (selection choice)]

private def newCode : List Code :=
  [⟨[(⟨4, []⟩, .make "None" [])], .call ⟨3, []⟩ newName [localArg 4] 1⟩,
   ⟨[(⟨0, []⟩, .make "OrientedBackend" [localArg 1, localArg 2, localArg 3])], .ret⟩]

private def selectionCode : List Code :=
  [⟨[(⟨5, []⟩, .ref ⟨1, [.deref, .field 2]⟩)], .call ⟨4, []⟩ borrowName [localArg 5] 1⟩,
   ⟨[(⟨3, []⟩, .ref ⟨4, []⟩)], .call ⟨2, []⟩ derefName [localArg 3] 2⟩,
   ⟨[], .call ⟨0, []⟩ cloneName [localArg 2] 3⟩,
   ⟨[], .drop ⟨4, []⟩ 4⟩,
   ⟨[], .ret⟩]

def runText (body : Capture) (fuel : Nat) (s : Store) : Option Store :=
  (compile body.text).bind fun g => run world g fuel 0 s

def runChecked (body : Capture) (image : Array String) (fuel : Nat) (s : Store) : Option Store :=
  if body.check image then runText body fuel s else none

theorem runChecked_eq (body : Capture) (image : Array String) (fuel : Nat) (s : Store)
    (accepted : body.check image = true) :
    runChecked body image fuel s = runText body fuel s := by
  simp [runChecked, accepted]

private def constructorFrame (s : Store) (inner orient : Val) : Store :=
  (s.set 1 inner).set 2 orient

private def accessorFrame (s : Store) (owner : Val) : Store :=
  (s.set 10 owner).set 1 (.ref 10 [])

def observeAccessor (t : Store) : Val × Val × Val × Option Val :=
  (t 0, t 10, t 4, load t ⟨2, [.deref]⟩)

private theorem dropFast (pre source : String) :
    drop? pre source =
      if pre.toList.isPrefixOf source.toList then some (String.ofList (source.toList.drop pre.length))
      else none := by
  have condition : source.startsWith pre = pre.toList.isPrefixOf source.toList := by
    apply Bool.eq_iff_iff.mpr
    exact String.startsWith_string_iff.trans List.isPrefixOf_iff_prefix.symm
  have rest : (source.drop pre.length).copy = String.ofList (source.toList.drop pre.length) := by
    rw [← String.toList_copy_drop, String.ofList_toList]
  simp only [drop?, condition, rest]

private theorem cutFast (suf source : String) :
    cut? suf source =
      if suf.toList.isSuffixOf source.toList then
        some (String.ofList (source.toList.take (source.length - suf.length)))
      else none := by
  have condition : source.endsWith suf = suf.toList.isSuffixOf source.toList := by
    apply Bool.eq_iff_iff.mpr
    rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff]
    simp
  have rest : (source.dropEnd suf.length).copy =
      String.ofList (source.toList.take (source.length - suf.length)) := by
    rw [← @String.length_toList source, ← String.toList_copy_dropEnd, String.ofList_toList]
  simp only [cut?, condition, rest]

attribute [local cbv_eval] dropFast cutFast
private theorem constructor_compiled : compile newCapture.text = some newCode := by cbv

private theorem accessor_compiled : compile selectionCapture.text = some selectionCode := by cbv

theorem new_exact (s : Store) (inner orient : Val) :
    (runText newCapture 2 (constructorFrame s inner orient)).map (· 0) =
      some (backendValue inner orient .free none) := by
  simp only [runText, constructor_compiled]
  rfl

/-- The accessor restores the complete owner, returns the cloned selection,
and invalidates the path borrowed through its dropped guard. -/
theorem orientation_selection_exact (s : Store) (inner orient : Val) (access : Access)
    (choice : Option Val) (sharedAllowed : access ≠ .exclusive) :
    let owner := backendValue inner orient access choice
    (runText selectionCapture 5 (accessorFrame s owner)).map observeAccessor =
      some (selection choice, owner, .released, none) := by
  simp only [runText, accessor_compiled]
  cases access <;> cases choice <;> first | rfl | contradiction

end RegexRel.OneReader.Cell
