module

public import RegexRel.SourceRelation.Checked.ReceiverSelection

/-! Interpret the wrapper's selection state as it crosses the forward
expression call. The unary wrapper compares orientation against its
promotion before dispatch, so the Auto arm can acquire an exclusive
selection loan. The canonical forward arm preserves the initial frame. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ForwardReceiver

open SourceMatch
open RelationModel (Request)
open ReceiverRoute (Receiver Wrapped)
open ReceiverSelection (Frame Loans)
open MatchRelG3RawNfa (NativeConfig)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

structure Code where
  promoted : Orientation
  equality : List Nat
  unary : List Nat
  binary : List Nat
  clear : List Nat
  deriving DecidableEq

def expected : Code :=
  ⟨.auto,[3,1,4,2,3,4],[6,1,7,5,6,7,1,5,3,2,8,1,3,9,1,9,5,6,5,4],
    [8,1,8,4,3,2,1],[2,6,2,5,6,1,4,5,3,4,2,3,3,3,2,5,4]⟩

def read (mir : String) : Option Code := do
  let rows := (Artifact.rows mir).toArray
  let equality ← CallRoute.lines rows [
    (5613,"fn analysis::<impl at src/analysis.rs:31:43: 31:52>::eq(_1: &Orientation, _2: &Orientation) -> bool {"),
    (5620,"    bb0: {"),
    (5621,"        _§ = discriminant((*_§));"),
    (5622,"        _§ = discriminant((*_§));"),
    (5623,"        _0 = Eq(move _§, move _§);"),
    (5624,"        return;")]
  let _ ← CallRoute.lines rows [
    (9021,r#"const analysis::<impl at src/analysis.rs:661:1: 661:45>::analyze_empty_expr::promoted[0]: &Orientation = {"#),
    (9025,"    bb0: {"),
    (9027,"        _0 = &_1;"),
    (9028,"        return;")]
  let promoted ← match ← rows[9026-1]? with
    | "        _1 = Orientation::Auto;" => some .auto
    | "        _1 = Orientation::Forward;" => some .forward
    | "        _1 = Orientation::Reversed;" => some .reversed
    | _ => none
  let unary ← CallRoute.lines rows [
    (73643,"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::analyze_empty_expr(_1: &OrientedBackend<'_>, _2: &Expr, _3: &Nfa, _4: &Config) -> BackendResult {"),
    (73675,"    bb0: {"),
    (73676,"        _§ = &((*_1).§: analysis::Orientation);"),
    (73677,r#"        _§ = const <analysis::OrientedBackend<'_> as analysis::RelationBackend>::analyze_empty_expr::promoted[0];"#),
    (73678,"        _§ = <Orientation as PartialEq>::eq(move _§, move _§) -> [return: bb§, unwind unreachable];"),
    (73681,"    bb1: {"),
    (73682,"        switchInt(move _§) -> [0: bb§, otherwise: bb§];"),
    (73685,"    bb2: {"),
    (73686,"        _§ = OrientedBackend::<'_>::clear_selection(copy _§) -> [return: bb§, unwind unreachable];"),
    (73689,"    bb3: {"),
    (73690,"        _§ = discriminant(((*_1).§: analysis::Orientation));"),
    (73691,"        switchInt(move _§) -> [0: bb§, 1: bb§, 2: bb§, otherwise: bb§];")]
  let binary ← CallRoute.lines rows [
    (8897,"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::analyze_binary_expr(_1: &OrientedBackend<'_>, _2: Query, _3: &Expr, _4: &Expr, _5: &Nfa, _6: &Nfa, _7: &Config) -> BackendResult {"),
    (8909,"    bb0: {"),
    (8910,"        _§ = discriminant(((*_1).§: analysis::Orientation));"),
    (8911,"        switchInt(move _§) -> [0: bb§, 1: bb§, 2: bb§, otherwise: bb§];")]
  let clear ← CallRoute.lines rows [
    (7285,"fn analysis::<impl at src/analysis.rs:398:1: 398:29>::clear_selection(_1: &OrientedBackend<'_>) -> () {"),
    (7294,"    bb0: {"),
    (7295,"        _§ = std::option::Option::<OrientationSelection>::None;"),
    (7296,"        _§ = &((*_1).§: std::cell::RefCell<std::option::Option<report::OrientationSelection>>);"),
    (7297,"        _§ = RefCell::<std::option::Option<OrientationSelection>>::borrow_mut(move _§) -> [return: bb§, unwind unreachable];"),
    (7300,"    bb1: {"),
    (7301,"        _§ = &mut _§;"),
    (7302,"        _§ = <RefMut<'_, std::option::Option<OrientationSelection>> as DerefMut>::deref_mut(move _§) -> [return: bb§, unwind unreachable];"),
    (7305,"    bb2: {"),
    (7306,"        drop((*_§)) -> [return: bb§, unwind unreachable];"),
    (7309,"    bb3: {"),
    (7310,"        (*_§) = move _§;"),
    (7311,"        drop(_§) -> [return: bb§, unwind unreachable];"),
    (7314,"    bb4: {"),
    (7315,"        return;")]
  return ⟨promoted,equality,unary,binary,clear⟩

structure Image (mir : String) where
  code : Code
  bound : read mir = some code
  exactCode : code = expected

def decode (mir : String) : Option (Image mir) :=
  match h : read mir with
  | none => none
  | some code => if same : code = expected then some ⟨code,h,same⟩ else none

inductive Event where
  | compare (equal : Bool)
  | borrowMut (cell : Nat)
  | dropSelection (value : Option Nat)
  | writeNone
  | releaseMut (guardReg : Nat)
  | dispatch (pc : Nat)
  deriving DecidableEq, Repr

def Code.clearCell (p : Code) (frame : Frame) : Option (Frame × List Event) := do
  let [noneAt,cell,2,loan,cellArg,1,borrowed,loanArg,dst,borrowArg,2,slot,3,written,src,released,4] :=
    p.clear | none
  guard (cell == cellArg && loan == loanArg && borrowed == borrowArg && dst == slot &&
    slot == written && noneAt == src && loan == released)
  let .shared 0 := frame.loans | none
  return (⟨none,.shared 0⟩,[.borrowMut 2,.dropSelection frame.selection,.writeNone,.releaseMut loan])

def Code.step (p : Code) (request : Request) (dir : Orientation) (frame : Frame) :
    Option (Frame × List Event) := do
  match request with
  | .pair .. =>
    let [dst,1,arg,forward,reverse,auto,1] := p.binary | none
    guard (dst == arg)
    let branch ← [forward,reverse,auto][CallRoute.orientationTag dir]?
    return (frame,[.dispatch branch])
  | .empty _ =>
    let [source,1,promoted,result,lhs,rhs,1,arg,unequal,equal,_,1,continuation,
      tag,1,discriminant,forward,reverse,auto,4] := p.unary | none
    let [a,1,b,2,x,y] := p.equality | none
    guard (a == x && b == y && source == lhs && promoted == rhs && result == arg &&
      tag == discriminant)
    let equalDir := CallRoute.orientationTag dir == CallRoute.orientationTag p.promoted
    let (after,events) ← match if equalDir then equal else unequal with
      | 2 => if continuation == 3 then p.clearCell frame else none
      | 3 => some (frame,[])
      | _ => none
    let branch ← [forward,reverse,auto][CallRoute.orientationTag dir]?
    return (after,.compare equalDir :: (events ++ [.dispatch branch]))

theorem forward_exact {mir : String} (image : Image mir) (x : Request) (frame : Frame) :
    image.code.step x .forward frame =
      some (frame,match x with | .empty _ => [.compare false,.dispatch 5] | .pair .. => [.dispatch 4]) := by
  rw [image.exactCode]
  cases x <;> rfl

theorem clear_exact {mir : String} (image : Image mir) (pattern : String) (value : Option Nat) :
    image.code.step (.empty pattern) .auto ⟨value,.shared 0⟩ =
      some (⟨none,.shared 0⟩,[.compare true,.borrowMut 2,.dropSelection value,.writeNone,
        .releaseMut 5,.dispatch 5]) := by
  rw [image.exactCode]
  rfl

theorem clear_open_loan {mir : String} (image : Image mir) (pattern : String)
    (frame : Frame) (active : frame.loans ≠ .shared 0) :
    image.code.step (.empty pattern) .auto frame = none := by
  rw [image.exactCode]
  cases frame with
  | mk selection loans =>
    cases loans with
    | exclusive => rfl
    | shared readers => cases readers <;> first | contradiction | rfl

def enter {mir cli : String} (image : Image mir) (acc : ReceiverSelection.Image mir cli)
    (viaCLI : Bool) (route : Route) (cfg : NativeConfig) (req : Request) : Option Frame := do
  guard (CallRoute.accepts acc.dispatch.receiver.calls route cfg)
  let trace ← DispatchRoute.express acc.dispatch viaCLI route req
  match trace.entry with
  | .automata _ => return ⟨none,.shared 0⟩
  | .oriented wrapper =>
    let (frame,_) ← image.code.step req wrapper.orientation ⟨wrapper.selection,.shared 0⟩
    return frame

open Classical in
theorem enter_exact {mir cli : String} (image : Image mir) (acc : ReceiverSelection.Image mir cli)
    (viaCLI : Bool) (route : Route) (cfg : NativeConfig) (req : Request) :
    enter image acc viaCLI route cfg req =
      if route.admitted cfg then some ⟨none,.shared 0⟩ else none := by
  let bound := ReceiverRoute.calls_bound acc.dispatch.receiverBound
  unfold enter
  by_cases allowed : route.admitted cfg
  · have accepted := (CallRoute.accepts_iff bound route cfg).mpr allowed
    simp only [accepted,guard,↓reduceIte,Bind.bind,allowed]
    rw [allowed.1,DispatchRoute.express_exact]
    cases viaCLI
    · rfl
    · change (image.code.step req .forward ⟨none,.shared 0⟩).bind _ = _
      rw [forward_exact]
      rfl
  · have rejected : CallRoute.accepts acc.dispatch.receiver.calls route cfg = false :=
      Bool.eq_false_iff.mpr (fun yes => allowed ((CallRoute.accepts_iff bound route cfg).mp yes))
    simp [rejected,guard,allowed]

/-- Carry the reached frame into report metadata. Admission stops before
the expression or accessor when the route or configured cap is rejected. -/
def atReport {mir cli : String} (image : Image mir) (acc : ReceiverSelection.Image mir cli)
    (viaCLI : Bool) (route : Route) (cfg : NativeConfig) (req : Request) :
    Option ReceiverSelection.Result := do
  let frame ← enter image acc viaCLI route cfg req
  let view ← ReceiverSelection.atReport acc viaCLI req
  guard (decide (frame = view.frame))
  return view

open Classical in
theorem at_report_exact {mir cli : String} (image : Image mir) (acc : ReceiverSelection.Image mir cli)
    (viaCLI : Bool) (route : Route) (cfg : NativeConfig) (req : Request) :
    atReport image acc viaCLI route cfg req =
      if route.admitted cfg then ReceiverSelection.atReport acc viaCLI req else none := by
  unfold atReport
  rw [enter_exact,ReceiverSelection.at_report]
  by_cases h : route.admitted cfg <;> simp [h,guard]

end RegexRel.SourceRelation.Checked.ForwardReceiver
