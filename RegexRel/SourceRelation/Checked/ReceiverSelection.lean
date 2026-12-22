module

public import RegexRel.SourceRelation.Checked.DispatchRoute

/-! Interpret the metadata accessor on the concrete report receiver.
The oriented receiver projects its RefCell, acquires one shared owner,
clones the Option value through that owner, and drops the temporary
owner. The Automata receiver runs the default body with no cell.
RefCell layout, pointer validity and native dispatch lowering are
external to this typed execution. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ReceiverSelection

open SourceMatch
open RelationModel (Request)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Code where
  field : Nat
  cell : Nat
  cellArg : Nat
  owner : Nat
  ownerRead : Nat
  ref : Nat
  refArg : Nat
  payload : Nat
  cloneArg : Nat
  dropOwner : Nat
  deriving DecidableEq, Repr

def canonical : Code := ⟨2,5,5,4,4,3,3,2,2,4⟩

def read (mir : String) : Option Code := do
  let rows := (Artifact.rows mir).toArray
  let [cell,field,owner,cellArg,ref,ownerRead,payload,refArg,cloneArg,dropOwner] ←
    CallRoute.lines rows [
      (6499, "fn RelationBackend::orientation_selection(_1: &Self) -> std::option::Option<OrientationSelection> {"),
      (6504, "        _0 = std::option::Option::<OrientationSelection>::None;"),
      (6505, "        return;"),
      (8672, "fn analysis::<impl at src/analysis.rs:661:1: 661:45>::orientation_selection(_1: &OrientedBackend<'_>) -> std::option::Option<OrientationSelection> {"),
      (8680, "    bb0: {"),
      (8681, "        _§ = &((*_1).§: std::cell::RefCell<std::option::Option<report::OrientationSelection>>);"),
      (8682, "        _§ = RefCell::<std::option::Option<OrientationSelection>>::borrow(move _§) -> [return: bb1, unwind unreachable];"),
      (8685, "    bb1: {"),
      (8686, "        _§ = &_§;"),
      (8687, "        _§ = <Ref<'_, std::option::Option<OrientationSelection>> as Deref>::deref(move _§) -> [return: bb2, unwind unreachable];"),
      (8690, "    bb2: {"),
      (8691, "        _0 = <std::option::Option<OrientationSelection> as Clone>::clone(copy _§) -> [return: bb3, unwind unreachable];"),
      (8694, "    bb3: {"),
      (8695, "        drop(_§) -> [return: bb4, unwind unreachable];"),
      (8698, "    bb4: {"),
      (8699, "        return;")] | none
  return ⟨field,cell,cellArg,owner,ownerRead,ref,refArg,payload,cloneArg,dropOwner⟩

structure Image (mir cli : String) where
  dispatch : DispatchRoute.Image mir cli
  code : Code
  source : read mir = some code
  exactCode : code = canonical

def load {mir cli : String} (dispatch : DispatchRoute.Image mir cli) : Option (Image mir cli) :=
  match h : read mir with
  | none => none
  | some c => if same : c = canonical then some ⟨dispatch,c,h,same⟩ else none

def decode (mir cli : String) : Option (Image mir cli) :=
  (DispatchRoute.decode mir cli).bind load

/-- The count before entry excludes the temporary owner inside the accessor.
An exclusive owner and an exhausted native borrow counter refuse a read. -/
inductive Loans where
  | shared (readers : Nat)
  | exclusive
  deriving DecidableEq, Repr

structure Frame where
  selection : Option Nat
  loans : Loans
  deriving DecidableEq, Repr

inductive Event where
  | acquire (owner : Nat)
  | clone (source : Nat)
  | release (owner : Nat)
  deriving DecidableEq, Repr

structure Result where
  value : Option Nat
  frame : Frame
  events : List Event
  deriving DecidableEq, Repr

def Code.oriented (code : Code) (limit : Nat) (frame : Frame) : Option Result := do
  guard (code.field == 2 && code.cell == code.cellArg)
  let .shared readers := frame.loans | none
  guard (decide (readers < limit))
  let borrowed : Frame := {frame with loans := .shared (readers + 1)}
  guard (code.owner == code.ownerRead && code.ref == code.refArg && code.payload == code.cloneArg)
  let copy := borrowed.selection
  guard (code.owner == code.dropOwner)
  let .shared remaining := borrowed.loans | none
  return ⟨copy,{borrowed with loans := .shared (remaining - 1)},
    [.acquire code.owner,.clone code.payload,.release code.dropOwner]⟩

def run {mir cli : String} (p : Image mir cli) (receiver : ReceiverRoute.Receiver)
    (limit : Nat) (loans : Loans) : Option Result := do
  let target ← p.dispatch.tables.select receiver DispatchRoute.MetadataMethod.selection.symbol
  match receiver, target with
  | .automata _, .defaultBody => return ⟨none,⟨none,loans⟩,[]⟩
  | .oriented wrapper, .oriented => p.code.oriented limit ⟨wrapper.selection,loans⟩
  | _, _ => none

theorem clone_releases_shared_owner {mir cli : String} (p : Image mir cli)
    (wrapper : ReceiverRoute.Wrapped) (limit readers : Nat) (room : readers < limit) :
    run p (.oriented wrapper) limit (.shared readers) =
      some ⟨wrapper.selection,⟨wrapper.selection,.shared readers⟩,[.acquire 4,.clone 2,.release 4]⟩ := by
  unfold run
  rw [p.exactCode,p.dispatch.tablesExact]
  simp only [DispatchRoute.Tables.select, DispatchRoute.MetadataMethod.symbol,
    DispatchRoute.expectedTables, Code.oriented, canonical, room, guard,
    Bind.bind, Nat.add_sub_cancel, beq_self_eq_true]
  rfl

theorem exclusive_rejects {mir cli : String} (p : Image mir cli)
    (wrapper : ReceiverRoute.Wrapped) (limit : Nat) :
    run p (.oriented wrapper) limit .exclusive = none := by
  unfold run
  rw [p.exactCode,p.dispatch.tablesExact]
  rfl

theorem default_no_cell {mir cli : String} (p : Image mir cli)
    (origin : ReceiverRoute.Origin) (limit : Nat) (loans : Loans) :
    run p (.automata origin) limit loans = some ⟨none,⟨none,loans⟩,[]⟩ := by
  unfold run
  rw [p.dispatch.tablesExact]
  rfl

/-- A resolved report uses a fresh receiver. The CLI accessor observes
its empty selection without leaving an active loan. The direct trait
default creates no loan at all. -/
theorem resolved_report {mir cli : String} (p : Image mir cli) (x : Request) (viaCLI : Bool)
    (limit : Nat) (positive : 0 < limit) :
    ∃ trace metadata view,
      DispatchRoute.resolve p.dispatch viaCLI RegexRel.SourceRelation.canonical x =
        some (trace,metadata) ∧
      run p trace.entry limit (.shared 0) = some view ∧
      view.value = metadata.selection ∧ view.frame = ⟨none,.shared 0⟩ ∧
      view.events = if viaCLI then [.acquire 4,.clone 2,.release 4] else [] := by
  rw [DispatchRoute.resolve_exact]
  cases viaCLI
  · exact ⟨_,_,_,rfl,default_no_cell p _ _ _,rfl,rfl,rfl⟩
  · exact ⟨_,_,_,rfl,clone_releases_shared_owner p _ _ _ positive,rfl,rfl,rfl⟩

def atReport {mir cli : String} (p : Image mir cli) (viaCLI : Bool) (x : Request) :
    Option Result := do
  let (trace,metadata) ← DispatchRoute.resolve p.dispatch viaCLI RegexRel.SourceRelation.canonical x
  let view ← run p trace.entry 1 (.shared 0)
  guard (view.value == metadata.selection)
  return view

theorem at_report {mir cli : String} (p : Image mir cli) (viaCLI : Bool) (x : Request) :
    atReport p viaCLI x =
      some ⟨none,⟨none,.shared 0⟩,if viaCLI then [.acquire 4,.clone 2,.release 4] else []⟩ := by
  unfold atReport
  rw [DispatchRoute.resolve_exact]
  cases viaCLI with
  | false =>
    change (run p (.automata (ReceiverRoute.directOrigin x)) 1 (.shared 0)).bind _ = _
    rw [default_no_cell]
    rfl
  | true =>
    change (run p (.oriented ⟨.cliPromotion,.forward,none⟩) 1 (.shared 0)).bind _ = _
    rw [clone_releases_shared_owner p _ 1 0 (by decide)]
    rfl

end RegexRel.SourceRelation.Checked.ReceiverSelection
