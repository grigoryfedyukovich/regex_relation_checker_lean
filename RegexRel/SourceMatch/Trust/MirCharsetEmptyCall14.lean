module

public import RegexRel.SourceMatch.Trust.MirSourceCall14
public import RegexRel.SourceMatch.Trust.MirCursorAdmission14

/-! CharSet::empty and the actual parse_class bb9 call. The external
Vec::new service is a logical empty-vector constructor in a vacant
owner cell. _1 is moved into _0; the same owner identity and generation
are retained. This is not a native allocator or layout theorem. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirCharsetEmptyCall14

open MirFrame14 MirSourceCall14
open MirBorrow14 (Cell)

inductive Value where
  | vecOwner (owner epoch : Nat)
  | setOwner (owner epoch : Nat)
  | flag (b : Bool)
  deriving DecidableEq, Repr

def copyable : Value → Bool
  | .flag _ => true
  | _ => false

abbrev Memory (α : Type) := Cell (List α)
abbrev Locals := Frame Value

def freshVec (c : Memory α) : Memory α :=
  {c with epoch := c.epoch+1,contents := some []}

def vecValue (c : Memory α) : Value := .vecOwner c.owner (c.epoch+1)
def setValue (c : Memory α) : Value := .setOwner c.owner (c.epoch+1)

/-- The only external constructor contract used here. A vacant owner
cell bears no existing vector or active loans; it becomes a vector
with the actual empty payload. -/
def vecNew (c : Memory α) (_ : Locals) : Option (Memory α × Value) :=
  if c.contents.isNone && c.loans.isEmpty then some (freshVec c,vecValue c)
  else none

inductive VecReturn : Memory α → Locals → Memory α → Value → Prop where
  | returned {c} (vacant : c.contents = none) (free : c.loans = []) :
      VecReturn c (args []) (freshVec c) (vecValue c)

theorem vec_sound (c : Memory α) (f : Locals) (d : Memory α) (v : Value)
    (ran : VecReturn c f d v) : vecNew c f = some (d,v) := by
  cases ran with
  | returned vacant free => simp [vecNew,vacant,free]

def firstFrame (c : Memory α) : Locals :=
  put empty 1 (some (vecValue c))

theorem vec_call (c : Memory α) (vacant : c.contents = none) (free : c.loans = []) :
    Call copyable VecReturn c empty [] 1 (freshVec c) (firstFrame c) :=
  .returned (.nil _) (.returned vacant free) rfl

/-- The returned owner of local _1 is moved into the CharSet aggregate,
not cloned or independently chosen. An owned vector is not Copy. -/
def aggregate (c : Memory α) (f : Locals) : Option Locals := do
  let (.vecOwner owner epoch,g) ← fetch copyable f (.move 1) | none
  if owner != c.owner || epoch != c.epoch then none else
    MirFrame14.init g 0 (.setOwner owner epoch)

def finalFrame (c : Memory α) : Locals :=
  put (put (firstFrame c) 1 none) 0 (some (setValue c))

theorem aggregate_exact (c : Memory α) :
    aggregate (freshVec c) (firstFrame c) = some (finalFrame c) := by
  simp [aggregate,firstFrame,finalFrame,fetch,vecValue,setValue,freshVec,
    MirFrame14.init,put,empty]

theorem vec_not_copyable (c : Memory α) :
    fetch copyable (firstFrame c) (.copy 1) = none := by
  simp [firstFrame,fetch,vecValue,copyable]

theorem final_locals (c : Memory α) :
    finalFrame c 0 = some (setValue c) ∧ finalFrame c 1 = none :=
  ⟨by simp [finalFrame],by simp [finalFrame]⟩

def emptyBody (c : Memory α) (f : Locals) : Option (Memory α × Locals) := do
  let (d,g) ← MirEffect14.call copyable vecNew c f [] 1
  let h ← aggregate d g
  return (d,h)

theorem empty_exact (c : Memory α) (vacant : c.contents = none) (free : c.loans = []) :
    emptyBody c empty = some (freshVec c,finalFrame c) := by
  unfold emptyBody
  rw [effect_sound copyable vecNew VecReturn vec_sound (vec_call c vacant free)]
  change (aggregate (freshVec c) (firstFrame c)).bind (fun h => some (freshVec c,h)) = _
  rw [aggregate_exact]
  rfl

theorem empty_occupied (c : Memory α) (xs : List α) (occupied : c.contents = some xs) :
    emptyBody c empty = none := by
  simp [emptyBody,MirEffect14.call,collect,vecNew,occupied]

theorem empty_borrowed (c : Memory α) (l : MirBorrow14.Loan) (ls : List MirBorrow14.Loan)
    (borrowed : c.loans = l::ls) : emptyBody c empty = none := by
  simp [emptyBody,MirEffect14.call,collect,vecNew,borrowed]

/-- First-party return rule of both CharSet::empty blocks. -/
inductive EmptyReturn : Memory α → Locals → Memory α → Value → Prop where
  | returned {c} (vacant : c.contents = none) (free : c.loans = []) :
      EmptyReturn c (args []) (freshVec c) (setValue c)

def emptyExec (c : Memory α) (f : Locals) : Option (Memory α × Value) := do
  let (d,g) ← emptyBody c f
  let v ← g 0
  return (d,v)

theorem empty_sound (c : Memory α) (f : Locals) (d : Memory α) (v : Value)
    (ran : EmptyReturn c f d v) : emptyExec c f = some (d,v) := by
  cases ran with
  | returned vacant free =>
    change emptyExec _ empty = _
    simp [emptyExec,empty_exact _ vacant free,finalFrame]

/-- parse_class bb9 passes no arguments to this first-party callee,
then _9 receives the sole empty-owner result. Other parser locals are
left intact; the newly allocated logical owner is authoritative. -/
theorem class_call (c : Memory α) (f : Locals)
    (vacant : c.contents = none) (free : c.loans = []) (dest : f 9 = none) :
    Call copyable EmptyReturn c f [] 9 (freshVec c) (put f 9 (some (setValue c))) :=
  .returned (.nil _) (.returned vacant free) dest

theorem class_executor (c : Memory α) (f : Locals)
    (vacant : c.contents = none) (free : c.loans = []) (dest : f 9 = none) :
    let after := put f 9 (some (setValue c))
    MirEffect14.call copyable emptyExec c f [] 9 = some (freshVec c,after) ∧
    after 9 = some (.setOwner c.owner (c.epoch+1)) ∧
    (freshVec c).contents = some [] ∧
    ∀ j, j ≠ 9 → after j = f j := by
  dsimp only
  exact ⟨effect_sound copyable emptyExec EmptyReturn empty_sound (class_call c f vacant free dest),
    by simp [setValue],rfl,fun j h => by simp [h]⟩

open MirCursorAdmission14 (Template BoundTemplate check)
open MirIntervalAdmission14 (select blockShape)

def emptyTemplate : Template := ⟨PublicPin.pin29407,[
  ([],"_1 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];"),
  (["_0 = CharSet { intervals: move _1 };"],"return;")]⟩

def classShape (b : PublicPin.Body) : Bool :=
  b.blocks[9]?.map blockShape == some
    ([],"_9 = CharSet::empty() -> [return: bb10, unwind unreachable];")

structure Image (rows : List String) : Type where
  checked : check rows emptyTemplate = true
  parserBound : PublicPin.Bound PublicPin.pin57282 rows
  parserCall : classShape PublicPin.pin57282 = true

def load (rows : List String) : Option (Image rows) :=
  if h : check rows emptyTemplate = true ∧
      PublicPin.pin57282.check rows = true ∧ classShape PublicPin.pin57282 = true then
    some ⟨h.1,PublicPin.Body.check_iff.mp h.2.1,h.2.2⟩
  else none

theorem Image.bound (im : Image rows) : BoundTemplate rows emptyTemplate := by
  have h := im.checked
  unfold check at h
  cases got : select emptyTemplate.body Fix04.PublicPin.pinBodies with
  | none => simp [got] at h
  | some b =>
    simp only [got,Option.any_some,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨b,got,PublicPin.Body.check_iff.mp h.1,h.2⟩

theorem Image.class_execution (im : Image rows) (c : Memory α) (f : Locals)
    (vacant : c.contents = none) (free : c.loans = []) (dest : f 9 = none) :
    BoundTemplate rows emptyTemplate ∧ PublicPin.Bound PublicPin.pin57282 rows ∧
    classShape PublicPin.pin57282 = true ∧
    Call copyable EmptyReturn c f [] 9 (freshVec c) (put f 9 (some (setValue c))) :=
  ⟨im.bound,im.parserBound,im.parserCall,class_call c f vacant free dest⟩

end RegexRel.SourceMatch.Trust.MirCharsetEmptyCall14
