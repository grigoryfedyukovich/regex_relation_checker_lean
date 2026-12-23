module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.Trust.NativeQuantBounds

/-! Execute repeat bb53–bb57 using the byte operands from the checked
quantifier branch and the body's existing span. The suffix tests still
run before either span constructor or the transfer of the body. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeQuantSpan

open MatchRelA4Unsupported (FrontendError)
open ParserFrames (Image)
open ParserReleases (Program)
open RegexSourceLanguage (Policy)
open RustAstAdapter (Span)
open RustParserRecursive (Parsed)
open RustParserStream (currentOffset sourceSpan)
open NativeQuantBounds (QuantifierSpan)

variable {mir : String}

structure Code (mir : String) : Prop where
  make : PublicPin.Bound PublicPin.pin27974 (Artifact.rows mir)
  join : PublicPin.Bound PublicPin.pin27985 (Artifact.rows mir)
  repeatBody : PublicPin.Bound PublicPin.pin54657 (Artifact.rows mir)
  braced : PublicPin.Bound PublicPin.pin55151 (Artifact.rows mir)

theorem pinned_code (im : Image mir)
    (make : PublicPin.Bound PublicPin.pin27974 (Artifact.rows mir))
    (join : PublicPin.Bound PublicPin.pin27985 (Artifact.rows mir)) :
    Code mir :=
  let bodies := (Repetition.decode_iff.mp im.base.number.grammarChecked).2.2
  ⟨make,join,bodies PublicPin.pin54657 (by simp [Repetition.bodies]),
    bodies PublicPin.pin55151 (by simp [Repetition.bodies])⟩

theorem checked (im : Image mir) (pin : PublicPin.Image mir.toUTF8 Fix04.PublicPin.pinBodies) :
    Code mir := by
  obtain ⟨make,join⟩ := BranchSpanJoins.constructors_bound mir pin
  exact pinned_code im make join

def certify (im : Image mir) : Option (PLift (Code mir)) :=
  let rows := Artifact.rows mir
  if make : PublicPin.pin27974.check rows = true then
    if join : PublicPin.pin27985.check rows = true then
      some ⟨pinned_code im (PublicPin.Body.check_iff.mp make) (PublicPin.Body.check_iff.mp join)⟩
    else none
  else none

def Code.makeSpan (_ : Code mir) (start stop : Nat) : Span := ⟨start,stop⟩
def Code.joinSpans (_ : Code mir) (left right : Span) : Span := BranchSpanJoins.join left right

theorem Code.make_exact (code : Code mir) (start stop : Nat) :
    BranchSpanJoins.newChecked mir start stop = some (code.makeSpan start stop) :=
  BranchSpanJoins.new_admitted mir start stop code.make

theorem Code.join_exact (code : Code mir) (left right : Span) :
    BranchSpanJoins.joinChecked mir left right = some (code.joinSpans left right) :=
  BranchSpanJoins.join_admitted mir left right code.join

def transfer (code : Code mir) (base : Parsed) (fields : QuantifierSpan) : Option Parsed := do
  let finish := fields.last.offset + 1
  guard (finish < 2^64)
  let suffix := code.makeSpan fields.first.offset finish
  let joined := code.joinSpans base.expr.span suffix
  return ⟨.repeat base.expr fields.bounds.lo fields.bounds.hi joined,fields.bounds.next⟩

def BaseExtent (s : ClassRoute.Ready) (i : Nat) (base : Parsed) : Prop :=
  i ≤ base.next ∧ base.expr.span = sourceSpan s.state.input i base.next

theorem transfer_exact (code : Code mir) (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (base : Parsed) (fields : QuantifierSpan)
    (extent : BaseExtent s i base)
    (got : NativeQuantBounds.read im p s base.next = some (.bounds fields)) :
    transfer code base fields = QuantFrames.transferredTree im s base fields.bounds := by
  obtain ⟨bounds,span,wide⟩ := NativeQuantBounds.read_span im p s base.next fields got
  have forward := (BranchSpanJoins.bound_progress im p s base.next fields.bounds bounds).1
  have start : base.expr.span.start ≤ currentOffset s.state.input base.next :=
    extent.2.symm ▸ (RustParserStream.span_valid s.state.input i base.next extent.1).1
  have stop : base.expr.span.stop ≤ currentOffset s.state.input fields.bounds.next :=
    extent.2.symm ▸
      (RustParserStream.span_valid s.state.input base.next fields.bounds.next forward.le).1
  have joined := QuantFrames.joined_span s.state.input base fields.bounds start stop
  rw [QuantFrames.transferred_tree_exact]
  simp only [transfer,guard,ite_eq_left wide,Pure.pure,Bind.bind,Option.bind_some,Code.makeSpan,Code.joinSpans]
  rw [← span]
  have same : BranchSpanJoins.join base.expr.span (sourceSpan s.state.input base.next fields.bounds.next) =
    (RustParserRepeat.repeated s.state.input base.expr fields.bounds).span := joined.symm
  rw [same]
  rfl

def afterBounds (code : Code mir) (program : Program) (im : Image mir) (s : ClassRoute.Ready)
    (i : Nat) (base : Parsed) (fields : QuantifierSpan) :
    Option (Except FrontendError Parsed × ParserFrames.Event) := do
  let suffix ← QuantFrames.readSuffix im s fields.bounds.next
  match suffix with
  | .clear =>
    let tree ← transfer code base fields
    QuantFrames.finish program i 57 [(82,.tree tree)] false
  | .unsupported c =>
    QuantFrames.localFailure program im i 35 41 base
      (QuantFrames.unsupportedSuffix s.state.input fields.bounds.next c)
  | .repeated c =>
    QuantFrames.localFailure program im i 52 65 base
      (QuantFrames.repeatedSuffix s.state.input fields.bounds.next c)

theorem after_bounds_exact (code : Code mir) (program : Program) (im : Image mir) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) (base : Parsed) (fields : QuantifierSpan)
    (extent : BaseExtent s i base)
    (got : NativeQuantBounds.read im p s base.next = some (.bounds fields)) :
    afterBounds code program im s i base fields = QuantFrames.afterBounds program im s i base fields.bounds := by
  rw [afterBounds,QuantFrames.afterBounds,transfer_exact code im p s i base fields extent got]
  rfl

def run (code : Code mir) (program : Program) (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (atom : Except FrontendError Parsed) : Option (Except FrontendError Parsed × ParserFrames.Event) :=
  let q := im.base.number.grammar
  match atom with
  | .error e => QuantFrames.finish program i q.atom.one [(3,.broken e)] false
  | .ok base => do
    guard (q.atom.zero == 4)
    match ← NativeQuantBounds.read im p s base.next with
    | .plain pc => QuantFrames.finish program i pc [(2,.tree base)] true
    | .bracedFailure pc error => QuantFrames.finish program i pc [(2,.tree base),(30,.broken error)] true
    | .bounds fields => afterBounds code program im s i base fields

theorem run_exact (code : Code mir) (program : Program) (im : Image mir) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) (atom : Except FrontendError Parsed)
    (extent : ∀ base, atom = .ok base → BaseExtent s i base) :
    run code program im p s i atom = QuantFrames.run program im p s i atom := by
  cases atom with
  | error error => rfl
  | ok base =>
    simp only [run,QuantFrames.run, ← NativeQuantBounds.read_erase]
    cases got : NativeQuantBounds.read im p s base.next with
    | none => rfl
    | some read =>
      cases read with
      | plain pc => rfl
      | bracedFailure pc error => rfl
      | bounds fields =>
        have exact := after_bounds_exact code program im p s i base fields (extent base rfl) got
        simp only [Bind.bind,Option.map_some,Option.bind_some,NativeQuantBounds.Read.value]
        rw [exact]

def lift (code : Code mir) (program : Program) (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (atom : NestedFrames.Attempt) : NestedFrames.Attempt := do
  let (child,trace) ← atom
  let (result,event) ← run code program im p s i child
  return (result,trace.join ⟨[event],QuantFrames.localHistory event⟩)

theorem lift_exact (code : Code mir) (program : Program) (im : Image mir) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) (atom : NestedFrames.Attempt)
    (extent : ∀ base log, atom = some (.ok base,log) → BaseExtent s i base) :
    lift code program im p s i atom = QuantFrames.lift program im p s i atom := by
  unfold lift QuantFrames.lift
  cases atom with
  | none => rfl
  | some pair =>
    obtain ⟨child,trace⟩ := pair
    simp only [Bind.bind,Option.bind_some]
    rw [run_exact code program im p s i child (fun base h => extent base trace (by rw [h]))]

end RegexRel.SourceMatch.Trust.NativeQuantSpan
