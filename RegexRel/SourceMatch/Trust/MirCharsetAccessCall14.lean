module

public import RegexRel.SourceMatch.Trust.MirSourceCall14
public import RegexRel.SourceMatch.Trust.MirCursorAdmission14
public import RegexRel.SourceRelation.Checked.ReachCatalog11

/-! Exact selected CharSet owner and field-accessor MIR regions.
The Vec operations are E3 logical contracts; the state stores the live
intervals rather than an independently supplied slice. Returning a slice
keeps its child loan live until the caller closes it, unlike is_empty.
This does not identify the logical cell with physical native memory. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirCharsetAccessCall14

open MirFrame14 MirSourceCall14
open MirBorrow14 (Cell Ref Kind read handle push reborrowShared release)

inductive Value where
  | setRef (r : Ref)
  | vecRef (r : Ref)
  | slice (r : Ref)
  | flag (b : Bool)
  deriving DecidableEq, Repr

def shared (r : Ref) : Bool := decide (r.loan.kind = .shared)

def copyable : Value → Bool
  | .setRef r | .vecRef r | .slice r => shared r
  | .flag _ => true

abbrev Locals := Frame Value
abbrev Memory (α : Type) := Cell (List α)

def entry (r : Ref) : Locals := args [.setRef r]

def fieldFrame (r child : Ref) : Locals := put (entry r) 2 (some (.vecRef child))

def field (c : Memory α) (f : Locals) : Option (Memory α × Locals) := do
  let .setRef r ← f 1 | none
  let (child,locked) ← reborrowShared c r
  let g ← MirFrame14.init f 2 (.vecRef child)
  return (locked,g)

theorem field_exact (c : Memory α) (r : Ref) (xs : List α)
    (live : read c r = some xs) :
    field c (entry r) = some (push c .shared,fieldFrame r (handle c .shared)) := by
  have active : MirBorrow14.active c r = true := by
    unfold MirBorrow14.read at live
    split at live
    · assumption
    · contradiction
  have content : c.contents = some xs := by simpa [MirBorrow14.read,active] using live
  simp [field,entry,args,install,put,empty,MirFrame14.init,fieldFrame,
    reborrowShared,active,content]

theorem field_refuses_stale (c : Memory α) (r : Ref)
    (inactive : MirBorrow14.active c r = false) : field c (entry r) = none := by
  simp [field,entry,args,install,put,reborrowShared,inactive]

inductive Op where
  | deref | isEmpty
  deriving DecidableEq, Repr

def value (op : Op) (r : Ref) (xs : List α) : Value :=
  match op with
  | .deref => .slice r
  | .isEmpty => .flag xs.isEmpty

/-- The external operation consumes the actual fresh argument and reads
the current vector field. Deref returns an identity-bearing slice with
the same reference token, not an independently supplied list of intervals. -/
def primitive (op : Op) (c : Memory α) (f : Locals) : Option (Memory α × Value) := do
  let .vecRef r ← f 1 | none
  if !shared r then none else
    let xs ← read c r
    pure (c,value op r xs)

inductive Return (op : Op) : Memory α → Locals → Memory α → Value → Prop where
  | returned {c r xs} (live : read c r = some xs) (legal : shared r = true) :
      Return op c (args [.vecRef r]) c (value op r xs)

theorem primitive_sound (op : Op) (c d : Memory α) (f : Locals) (v : Value)
    (ran : Return op c f d v) : primitive op c f = some (d,v) := by
  cases ran with
  | returned live legal =>
    simp [primitive,args,install,put,live,legal]

def intervalsFrame (r child : Ref) : Locals :=
  put (fieldFrame r child) 0 (some (.slice child))

def isEmptyFrame (r child : Ref) (b : Bool) : Locals :=
  put (put (fieldFrame r child) 2 none) 0 (some (.flag b))

theorem intervals_call (c : Memory α) (r : Ref) (xs : List α)
    (live : read c r = some xs) :
    let child := handle c .shared
    let locked := push c .shared
    Call copyable (Return .deref) locked (fieldFrame r child) [.copy 2] 0
      locked (intervalsFrame r child) := by
  dsimp only
  have contents : c.contents = some xs := by
    unfold MirBorrow14.read at live; split at live <;> simp_all
  let child := handle c .shared
  let locked := push c .shared
  let f := fieldFrame r child
  have evaluated : OperandRuns copyable f [.copy 2] [.vecRef child] f :=
    .cons (.copy (by simp [f,fieldFrame]) (by rfl)) (.nil _)
  have returned : Return .deref locked (args [.vecRef child]) locked (.slice child) :=
    .returned ((MirBorrow14.read_new c .shared).trans contents) rfl
  have vacant : f 0 = none := by simp [f,fieldFrame,entry,args,install,put,empty]
  exact .returned evaluated returned vacant

theorem isEmpty_call (c : Memory α) (r : Ref) (xs : List α)
    (live : read c r = some xs) :
    let child := handle c .shared
    let locked := push c .shared
    Call copyable (Return .isEmpty) locked (fieldFrame r child) [.move 2] 0
      locked (isEmptyFrame r child xs.isEmpty) := by
  dsimp only
  have contents : c.contents = some xs := by
    unfold MirBorrow14.read at live; split at live <;> simp_all
  let child := handle c .shared
  let locked := push c .shared
  let f := fieldFrame r child
  have evaluated : OperandRuns copyable f [.move 2] [.vecRef child] (put f 2 none) :=
    .cons (.move (by simp [f,fieldFrame])) (.nil _)
  have returned : Return .isEmpty locked (args [.vecRef child]) locked (.flag xs.isEmpty) :=
    .returned ((MirBorrow14.read_new c .shared).trans contents) rfl
  have vacant : put f 2 none 0 = none := by simp [f,fieldFrame,entry,args,install,put,empty]
  exact .returned evaluated returned vacant

/-- Both basic blocks of 29936. The child stays live after return because
the returned slice shares that loan. No contents are copied into _0. -/
def intervalsBody (c : Memory α) (f : Locals) : Option (Memory α × Locals) := do
  let (locked,g) ← field c f
  MirEffect14.call copyable (primitive .deref) locked g [.copy 2] 0

/-- Both basic blocks of 30805. The _2 reference is moved, and its loan
ends at the bool return, unlike the slice returned from intervals. -/
def isEmptyBody (c : Memory α) (f : Locals) : Option (Memory α × Locals) := do
  let (locked,g) ← field c f
  let .vecRef child ← g 2 | none
  let (after,h) ← MirEffect14.call copyable (primitive .isEmpty) locked g [.move 2] 0
  let d ← release after child
  return (d,h)

theorem intervals_exact (c : Memory α) (r : Ref) (xs : List α)
    (live : read c r = some xs) :
    intervalsBody c (entry r) = some (push c .shared,intervalsFrame r (handle c .shared)) := by
  unfold intervalsBody
  rw [field_exact c r xs live]
  exact effect_sound copyable (primitive .deref) (Return .deref) (fun before f after v ran => primitive_sound .deref before after f v ran)
    (intervals_call c r xs live)

theorem isEmpty_exact (c : Memory α) (r : Ref) (xs : List α)
    (live : read c r = some xs) :
    isEmptyBody c (entry r) =
      some ({c with next := c.next+1}, isEmptyFrame r (handle c .shared) xs.isEmpty) := by
  unfold isEmptyBody
  rw [field_exact c r xs live]
  have call := effect_sound copyable (primitive .isEmpty) (Return .isEmpty) (fun before f after v ran => primitive_sound .isEmpty before after f v ran)
    (isEmpty_call c r xs live)
  simp [fieldFrame] at call ⊢
  rw [call]
  simp only [Option.bind_some,MirBorrow14.child_release]

def readSlice (c : Memory α) : Value → Option (List α)
  | .slice r => if shared r then read c r else none
  | _ => none

theorem returned_slice (c : Memory α) (r : Ref) (xs : List α)
    (live : read c r = some xs) :
    let child := handle c .shared
    let locked := push c .shared
    intervalsBody c (entry r) = some (locked,intervalsFrame r child) ∧
    (intervalsFrame r child) 0 = some (.slice child) ∧
    readSlice locked (.slice child) = some xs ∧
    release locked child = some {c with next := c.next+1} := by
  dsimp only
  have contents : c.contents = some xs := by
    unfold MirBorrow14.read at live; split at live <;> simp_all
  exact ⟨intervals_exact c r xs live,by simp [intervalsFrame],
    by
      simp only [readSlice,show shared (handle c .shared) = true from rfl,ite_true]
      exact (MirBorrow14.read_new c .shared).trans contents,
    MirBorrow14.child_release c .shared⟩

theorem returned_slice_released (c : Memory α) (valid : MirBorrow14.Valid c) :
    readSlice {c with next := c.next+1} (.slice (handle c .shared)) = none := by
  have notLoan : (handle c .shared).loan ∉ c.loans := by
    intro h
    have before := valid.1 _ h
    simp [handle] at before
  have inactive : MirBorrow14.active {c with next := c.next+1} (handle c .shared) = false := by
    unfold MirBorrow14.active
    simp only [handle, true_and, decide_eq_false_iff_not]
    intro eq
    have mem : (handle c .shared).loan ∈ c.loans := List.mem_of_mem_head? eq
    exact notLoan mem
  simp [readSlice,MirBorrow14.read,inactive]

theorem isEmpty_locals (c : Memory α) (r : Ref) (xs : List α)
    (live : read c r = some xs) :
    let f := isEmptyFrame r (handle c .shared) xs.isEmpty
    isEmptyBody c (entry r) = some ({c with next := c.next+1}, f) ∧
    f 0 = some (.flag xs.isEmpty) ∧ f 2 = none ∧ f 1 = some (.setRef r) ∧
    read {c with next := c.next+1} r = some xs := by
  dsimp only
  refine ⟨isEmpty_exact c r xs live,by simp [isEmptyFrame],by simp [isEmptyFrame],
    by simp [isEmptyFrame,fieldFrame,entry,args,install,put],?_⟩
  simpa [MirBorrow14.read,MirBorrow14.active] using live

/-- As a first-party callee, intervals returns the child loan itself.
The caller owns the resulting scope; the callee's scratch frame is hidden. -/
inductive IntervalsReturn : Memory α → Locals → Memory α → Value → Prop where
  | returned {c r xs} (live : read c r = some xs) :
      IntervalsReturn c (entry r) (push c .shared) (.slice (handle c .shared))

def intervalsExec (c : Memory α) (f : Locals) : Option (Memory α × Value) := do
  let (d,g) ← intervalsBody c f
  let v ← g 0
  return (d,v)

theorem intervals_return_sound (c : Memory α) (f : Locals) (d : Memory α) (v : Value)
    (ran : IntervalsReturn c f d v) : intervalsExec c f = some (d,v) := by
  cases ran with
  | returned live =>
    simp [intervalsExec,intervals_exact _ _ _ live,intervalsFrame]

inductive IsEmptyReturn : Memory α → Locals → Memory α → Value → Prop where
  | returned {c r xs} (live : read c r = some xs) :
      IsEmptyReturn c (entry r) {c with next := c.next+1} (.flag xs.isEmpty)

def isEmptyExec (c : Memory α) (f : Locals) : Option (Memory α × Value) := do
  let (d,g) ← isEmptyBody c f
  let v ← g 0
  return (d,v)

theorem isEmpty_return_sound (c : Memory α) (f : Locals) (d : Memory α) (v : Value)
    (ran : IsEmptyReturn c f d v) : isEmptyExec c f = some (d,v) := by
  cases ran with
  | returned live =>
    simp [isEmptyExec,isEmpty_exact _ _ _ live,isEmptyFrame]

/-- alphabet_boundaries bb9 calls intervals(copy _12) into _11.
The caller's actual reference must be live and shared. -/
theorem boundaries_call (c : Memory α) (r : Ref) (xs : List α) (f : Locals)
    (live : read c r = some xs) (legal : shared r = true)
    (receiver : f 12 = some (.setRef r)) (vacant : f 11 = none) :
    Call copyable IntervalsReturn c f [.copy 12] 11 (push c .shared)
      (put f 11 (some (.slice (handle c .shared)))) := by
  have argsRun : OperandRuns copyable f [.copy 12] [.setRef r] f :=
    .cons (.copy receiver legal) (.nil _)
  exact .returned argsRun (.returned live) vacant

theorem boundaries_iterator_input (c : Memory α) (r : Ref) (xs : List α) (f : Locals)
    (live : read c r = some xs) (legal : shared r = true)
    (receiver : f 12 = some (.setRef r)) (vacant : f 11 = none) :
    let after := put f 11 (some (.slice (handle c .shared)))
    MirEffect14.call copyable intervalsExec c f [.copy 12] 11 =
      some (push c .shared,after) ∧
      (do let (arg,rest) ← fetch copyable after (.move 11)
          let entries ← readSlice (push c .shared) arg
          return (entries,rest)) = some (xs,put after 11 none) := by
  dsimp only
  have ran := boundaries_call c r xs f live legal receiver vacant
  refine ⟨effect_sound copyable intervalsExec IntervalsReturn intervals_return_sound ran,?_⟩
  have readBack := (returned_slice c r xs live).2.2.1
  simp [fetch,readBack]

/-- Builder::transition bb0 moves the _6 loan into CharSet::is_empty,
returns the actual bool into _5, then bb1 moves that bool for the switch.
The logical caller may use the result only after the actual child call. -/
theorem transition_call (c : Memory α) (r : Ref) (xs : List α) (f : Locals)
    (live : read c r = some xs)
    (receiver : f 6 = some (.setRef r)) (vacant : f 5 = none) :
    Call copyable IsEmptyReturn c f [.move 6] 5 {c with next := c.next+1}
      (put (put f 6 none) 5 (some (.flag xs.isEmpty))) := by
  have argsRun : OperandRuns copyable f [.move 6] [.setRef r] (put f 6 none) :=
    .cons (.move receiver) (.nil _)
  exact .returned argsRun (.returned live) (by simp [vacant])

theorem transition_switch (c : Memory α) (r : Ref) (xs : List α) (f : Locals)
    (live : read c r = some xs)
    (receiver : f 6 = some (.setRef r)) (vacant : f 5 = none) :
    let after := put (put f 6 none) 5 (some (.flag xs.isEmpty))
    MirEffect14.call copyable isEmptyExec c f [.move 6] 5 =
      some ({c with next := c.next+1},after) ∧
      after 6 = none ∧
      (do let (.flag b,rest) ← fetch copyable after (.move 5) | none
          pure (if b then 4 else 2,rest)) =
        some (if xs.isEmpty then 4 else 2,put after 5 none) := by
  dsimp only
  have ran := transition_call c r xs f live receiver vacant
  exact ⟨effect_sound copyable isEmptyExec IsEmptyReturn isEmpty_return_sound ran,
    by simp,by simp [fetch]⟩

open MirCursorAdmission14 (Template BoundTemplate check)
open MirIntervalAdmission14 (select blockShape)

def intervalsTemplate : Template := ⟨PublicPin.pin29936,[
  (["_2 = &((*_1).0: std::vec::Vec<charset::Interval>);"],
   "_0 = <Vec<Interval> as Deref>::deref(copy _2) -> [return: bb1, unwind unreachable];"),
  ([],"return;")]⟩

def isEmptyTemplate : Template := ⟨PublicPin.pin30805,[
  (["_2 = &((*_1).0: std::vec::Vec<charset::Interval>);"],
   "_0 = Vec::<Interval>::is_empty(move _2) -> [return: bb1, unwind unreachable];"),
  ([],"return;")]⟩

def templates : List Template := [intervalsTemplate,isEmptyTemplate]

def boundariesBody : Option PublicPin.Body :=
  RegexRel.SourceRelation.Checked.Reach11.supplements.find? (fun b => b.first == 31508)

def boundariesShape (b : PublicPin.Body) : Bool :=
  b.blocks[9]?.map blockShape == some
    ([],"_11 = CharSet::intervals(copy _12) -> [return: bb10, unwind unreachable];") &&
  b.blocks[10]?.map blockShape == some
    ([],"_10 = <&[Interval] as IntoIterator>::into_iter(move _11) -> [return: bb11, unwind unreachable];")

def transitionShape (b : PublicPin.Body) : Bool :=
  b.blocks[0]?.map blockShape == some
    (["_13 = const false;","_13 = const true;","_6 = &_4;"],
    "_5 = CharSet::is_empty(move _6) -> [return: bb1, unwind unreachable];") &&
  b.blocks[1]?.map blockShape == some ([],
    "switchInt(move _5) -> [0: bb2, otherwise: bb4];")

structure Image (rows : List String) : Type where
  checked : templates.all (check rows) = true
  boundaries : PublicPin.Body
  selected : boundariesBody = some boundaries
  boundariesBound : PublicPin.Bound boundaries rows
  boundariesChecked : boundariesShape boundaries = true
  transitionBound : PublicPin.Bound PublicPin.pin52233 rows
  transitionChecked : transitionShape PublicPin.pin52233 = true

def load (rows : List String) : Option (Image rows) :=
  match hs : boundariesBody with
  | none => none
  | some b =>
    if h : templates.all (check rows) = true ∧ b.check rows = true ∧
      boundariesShape b = true ∧ PublicPin.pin52233.check rows = true ∧
      transitionShape PublicPin.pin52233 = true then
      some ⟨h.1,b,hs,PublicPin.Body.check_iff.mp h.2.1,h.2.2.1,
        PublicPin.Body.check_iff.mp h.2.2.2.1,h.2.2.2.2⟩
    else none

theorem Image.bound (im : Image rows) (t : Template) (member : t ∈ templates) :
    BoundTemplate rows t := by
  have h := List.all_eq_true.mp im.checked t member
  unfold check at h
  cases got : select t.body Fix04.PublicPin.pinBodies with
  | none => simp [got] at h
  | some b =>
    simp only [got,Option.any_some,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨b,got,PublicPin.Body.check_iff.mp h.1,h.2⟩

theorem Image.intervals_execution (im : Image rows) (c : Memory α) (r : Ref) (xs : List α)
    (live : read c r = some xs) :
    BoundTemplate rows intervalsTemplate ∧
      intervalsBody c (entry r) = some (push c .shared,intervalsFrame r (handle c .shared)) ∧
      readSlice (push c .shared) (.slice (handle c .shared)) = some xs := by
  have h := returned_slice c r xs live
  exact ⟨im.bound intervalsTemplate (by simp [templates]),h.1,h.2.2.1⟩

theorem Image.isEmpty_execution (im : Image rows) (c : Memory α) (r : Ref) (xs : List α)
    (live : read c r = some xs) :
    BoundTemplate rows isEmptyTemplate ∧
      isEmptyBody c (entry r) = some ({c with next := c.next+1},
        isEmptyFrame r (handle c .shared) xs.isEmpty) :=
  ⟨im.bound isEmptyTemplate (by simp [templates]),isEmpty_exact c r xs live⟩

theorem Image.boundaries_execution (im : Image rows) (c : Memory α) (r : Ref)
    (xs : List α) (f : Locals) (live : read c r = some xs) (legal : shared r = true)
    (receiver : f 12 = some (.setRef r)) (vacant : f 11 = none) :
    PublicPin.Bound im.boundaries rows ∧ boundariesShape im.boundaries = true ∧
    BoundTemplate rows intervalsTemplate ∧
    Call copyable IntervalsReturn c f [.copy 12] 11 (push c .shared)
      (put f 11 (some (.slice (handle c .shared)))) :=
  ⟨im.boundariesBound,im.boundariesChecked,im.bound intervalsTemplate (by simp [templates]),
    boundaries_call c r xs f live legal receiver vacant⟩

theorem Image.transition_execution (im : Image rows) (c : Memory α) (r : Ref)
    (xs : List α) (f : Locals) (live : read c r = some xs)
    (receiver : f 6 = some (.setRef r)) (vacant : f 5 = none) :
    PublicPin.Bound PublicPin.pin52233 rows ∧ transitionShape PublicPin.pin52233 = true ∧
    BoundTemplate rows isEmptyTemplate ∧
    Call copyable IsEmptyReturn c f [.move 6] 5 {c with next := c.next+1}
      (put (put f 6 none) 5 (some (.flag xs.isEmpty))) :=
  ⟨im.transitionBound,im.transitionChecked,im.bound isEmptyTemplate (by simp [templates]),
    transition_call c r xs f live receiver vacant⟩

end RegexRel.SourceMatch.Trust.MirCharsetAccessCall14
