module

public import RegexRel.SourceMatch.Trust.NestedFrames
public import RegexRel.SourceMatch.Trust.QuantBraceFrames

/-! A repeat call takes the smaller atom's return and executes the decoded
quantifier and suffix decisions before entering its own return blocks. A
failed atom reaches the residual conversion without acquiring the base.
Once acquired, the base is either moved to the return value or dropped
after a locally constructed or converted diagnostic. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.QuantFrames

open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirWire (nativeError)
open MatchRelG3Lift (publicError)
open ParserFrames (Image raw)
open ParserReleases (Program Value close identityResidual)
open ParserSites (Fault Result)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed nextChar)
open RustParserRepeat (Bounds)
open RustParserStream (currentOffset sourceSpan)

variable {mir : String}

inductive Quantifier where
  | plain (pc : Nat)
  | bracedFailure (pc : Nat) (error : FrontendError)
  | bounds (value : Bounds)

def cursor (im : Image mir) : CursorRoute.Image mir :=
  im.base.charset.norm.classes.sh.esc.cls.cursor

/-- The short operators consume the selected tuple. The braced arm runs
the checked decimal callbacks and resumes from their actual result. -/
def readQuantifier (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) : Option Quantifier := do
  let q := im.base.number.grammar
  let cur := cursor im
  let look ← CursorRoute.peek cur.program {s.state with pos := i}
  let pc := Repetition.dispatch q (look.map RustParserStream.Entry.character)
  match pc with
  | 8 | 9 => return .plain pc
  | 10 =>
    match ← QuantBraceFrames.enter im p s i with
    | .ok b =>
      guard (q.braced.zero == 22)
      return .bounds b
    | .error e => return .bracedFailure q.braced.one e
  | 11 | 12 | 13 =>
    let ⟨some _, next, _⟩ ← CursorRoute.bump cur.program {s.state with pos := i} | none
    match pc with
    | 11 => return .bounds ⟨q.questionMin, some q.questionMax, next, false⟩
    | 12 => return .bounds ⟨q.plusMin, none, next, false⟩
    | _ => return .bounds ⟨q.starMin, none, next, false⟩
  | _ => none

inductive Suffix where
  | clear
  | unsupported (c : Char)
  | repeated (c : Char)

def suffixDecision (q : Repetition.Program) (look : Option Char) : Option Suffix :=
  match Repetition.suffixEdge q look, look with
  | 53, _ => some .clear
  | 27, some c => some (.unsupported c)
  | 42, some c => some (.repeated c)
  | _, _ => none

def unsupportedSuffix (input : String) (i : Nat) (c : Char) : Fault :=
  ParserSites.decline .lazyOrPossessive (sourceSpan input i (i+1))
    ("lazy or possessive quantifier suffix " ++ MatchCLI.showChar c ++ " is not supported") .suffix

def repeatedSuffix (input : String) (i : Nat) (c : Char) : Fault :=
  ParserSites.bad .repeatedQuantifier (sourceSpan input i (i+1))
    ("multiple quantifiers are not allowed; found " ++ MatchCLI.showChar c)


def Suffix.fault (input : String) (i : Nat) : Suffix → Option Fault
  | .clear => none
  | .unsupported c => some (unsupportedSuffix input i c)
  | .repeated c => some (repeatedSuffix input i c)

/-- Both suffix selectors inspect the same unconsumed cursor position. -/
def readSuffix (im : Image mir) (s : ClassRoute.Ready) (i : Nat) : Option Suffix := do
  let look ← CursorRoute.peek (cursor im).program {s.state with pos := i}
  suffixDecision im.base.number.grammar (look.map RustParserStream.Entry.character)

def finish (program : Program) (i pc : Nat) (live : List (Nat × Value)) (owned : Bool) :
    Option (Except FrontendError Parsed × ParserFrames.Event) := do
  let out ← close program identityResidual .repeat pc live [(88, owned)]
  return (out.output, ⟨.repeat, i, pc, out.drops⟩)

def localFailure (program : Program) (im : Image mir) (i pc reg : Nat) (base : Parsed)
    (fault : Fault) : Option (Except FrontendError Parsed × ParserFrames.Event) := do
  let error ← (LeafErrorExec.run im.faults fault.report).map LeafErrorExec.Receipt.output
  finish program i pc [(2, .tree base), (reg, .error error)] true


/-- The quantifier end is taken from the checked cursor offset callback.
The base payload becomes the body of the newly owned expression. -/
def transferredTree (im : Image mir) (s : ClassRoute.Ready) (base : Parsed)
    (bound : Bounds) : Option Parsed := do
  let stop ← CursorRoute.offset (cursor im).program {s.state with pos := bound.next}
  return ⟨.repeat base.expr bound.lo bound.hi ⟨base.expr.span.start, stop⟩, bound.next⟩

theorem transferred_tree_exact (im : Image mir) (s : ClassRoute.Ready) (base : Parsed)
    (bound : Bounds) :
    transferredTree im s base bound =
      some ⟨RustParserRepeat.repeated s.state.input base.expr bound, bound.next⟩ := by
  rw [transferredTree, CursorRoute.offset_exact _ _ s.entries]
  rfl

/-- If the supplied base ends where the quantifier starts and the
quantifier range advances, the native span join takes the base start
and quantifier end. -/
theorem joined_span (input : String) (base : Parsed) (bound : Bounds)
    (start : base.expr.span.start ≤ currentOffset input base.next)
    (stop : base.expr.span.stop ≤ currentOffset input bound.next) :
    (RustParserRepeat.repeated input base.expr bound).span =
      ⟨min base.expr.span.start (currentOffset input base.next),
        max base.expr.span.stop (currentOffset input bound.next)⟩ := by
  rw [min_eq_left start, max_eq_right stop]
  rfl

def afterBounds (program : Program) (im : Image mir) (s : ClassRoute.Ready)
    (i : Nat) (base : Parsed) (bound : Bounds) : Option (Except FrontendError Parsed × ParserFrames.Event) := do
  let suffix ← readSuffix im s bound.next
  match suffix with
  | .clear =>
    -- bb55 clears _88 and moves _2 into the box used by the new tree.
    let tree ← transferredTree im s base bound
    finish program i 57 [(82, .tree tree)] false
  | .unsupported c => localFailure program im i 35 41 base (unsupportedSuffix s.state.input bound.next c)
  | .repeated c => localFailure program im i 52 65 base (repeatedSuffix s.state.input bound.next c)

/-- The single return event belongs to this repeat call. The smaller atom
call's trace is already complete and can be prepended by the caller. -/
def run (program : Program) (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (atom : Except FrontendError Parsed) :
    Option (Except FrontendError Parsed × ParserFrames.Event) :=
  let q := im.base.number.grammar
  match atom with
  | .error e => finish program i q.atom.one [(3, .broken e)] false
  | .ok base => do
    guard (q.atom.zero == 4)
    match ← readQuantifier im p s base.next with
    | .plain pc => finish program i pc [(2, .tree base)] true
    | .bracedFailure pc e => finish program i pc [(2, .tree base), (30, .broken e)] true
    | .bounds bound => afterBounds program im s i base bound

private theorem grammar_exact (im : Image mir) :
    im.base.number.grammar = Repetition.canonical :=
  (Repetition.decode_iff.mp im.base.number.grammarChecked).2.1

/- Reconstructed from the NativeQuantSpan.lift call and the repeat footprint. -/
def localHistory (e : ParserFrames.Event) : List RecursiveCleanup.Event :=
  let held : RecursiveCleanup.Owner := ⟨.repeatAtom,1⟩
  match e.pc with
  | 8 | 9 => [⟨.transfer,e.pc,held⟩]
  | 57 => [⟨.transfer,55,held⟩]
  | _ => e.drops.map fun d => ⟨.drop,d.1,held⟩

def lift (program : Program) (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (atom : NestedFrames.Attempt) : NestedFrames.Attempt := do
  let (child,trace) ← atom
  let (result,event) ← run program im p s i child
  return (result,trace.join ⟨[event],localHistory event⟩)

private def view (r : Option (Except FrontendError Parsed × ParserFrames.Event)) :=
  r.map fun (answer,event) => (answer,localHistory event)

private theorem bounds_exact (im : Image mir) (s : ClassRoute.Ready)
    (i : Nat) (base : Parsed) (bound : Bounds) :
    view (afterBounds ParserReleases.canonical im s i base bound) =
      let held : RecursiveCleanup.Owner := ⟨.repeatAtom,1⟩
      match Repetition.suffix Repetition.canonical s.state.input bound.next with
      | none => some (.ok ⟨RustParserRepeat.repeated s.state.input base.expr bound,bound.next⟩,
        [⟨.transfer,55,held⟩])
      | some e => some (raw (.error e),[⟨.drop,60,held⟩]) := by
  have selected : readSuffix im s bound.next =
      suffixDecision Repetition.canonical (nextChar s.state.input bound.next) := by
    unfold readSuffix
    rw [CursorRoute.peek_exact _ _ s.entries,grammar_exact im]
    rfl
  rw [afterBounds,selected,Repetition.suffix]
  cases look : nextChar s.state.input bound.next with
  | none =>
    simp only [suffixDecision,show Repetition.suffixEdge Repetition.canonical none = 53 from rfl,
      Bind.bind,Option.bind_some,transferred_tree_exact]
    rfl
  | some c =>
    simp only [suffixDecision,Repetition.suffix_edge_exact]
    by_cases early : c = '?' ∨ c = '+'
    · simp only [ite_eq_left early,Bind.bind,Option.bind_some,localFailure,
        LeafErrorExec.run_exact,FaultReturn.before_default_exact]
      rfl
    · by_cases later : c = '*' ∨ c = '{'
      · simp only [ite_eq_right early,ite_eq_left later,Bind.bind,Option.bind_some,
          localFailure,LeafErrorExec.run_exact,FaultReturn.before_default_exact]
        rfl
      · simp only [ite_eq_right early,ite_eq_right later,Bind.bind,Option.bind_some,
          transferred_tree_exact]
        rfl

theorem quantifier_exact (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) :
    readQuantifier im p s i =
      match Repetition.quant Repetition.canonical p s.state.input i with
      | .ok none => some (.plain (if (nextChar s.state.input i).isNone then 8 else 9))
      | .ok (some bound) => some (.bounds bound)
      | .error e => some (.bracedFailure 23 (publicError (nativeError e))) := by
  unfold readQuantifier Repetition.quant
  dsimp only
  rw [grammar_exact im,CursorRoute.peek_exact _ _ s.entries]
  unfold nextChar
  cases read : RustParserStream.peek s.state.input i with
  | none => rfl
  | some e =>
    simp only [Option.map_some,Bind.bind,Option.bind_some]
    by_cases star : e.character = '*'
    · rw [star]
      simp only [show Repetition.dispatch Repetition.canonical (some '*') = 13 from rfl]
      rw [CursorRoute.bump_exact _ _ s.entries s.width,read]
      rfl
    by_cases plus : e.character = '+'
    · rw [plus]
      simp only [show Repetition.dispatch Repetition.canonical (some '+') = 12 from rfl]
      rw [CursorRoute.bump_exact _ _ s.entries s.width,read]
      rfl
    by_cases query : e.character = '?'
    · rw [query]
      simp only [show Repetition.dispatch Repetition.canonical (some '?') = 11 from rfl]
      rw [CursorRoute.bump_exact _ _ s.entries s.width,read]
      rfl
    by_cases brace : e.character = '{'
    · rw [brace]
      simp only [show Repetition.dispatch Repetition.canonical (some '{') = 10 from rfl,
        QuantBraceFrames.enter_exact im p s i e read,NumberClosure.braces_exact _ _ _ _ s.width,
        grammar_exact im,Option.map_some]
      cases Repetition.braces Repetition.canonical.digits Repetition.canonical.brace p s.state.input i <;> rfl
    · rw [Repetition.dispatch_other _ star plus query brace]
      rfl

private theorem run_exact (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (input : Result Parsed) :
    view (run ParserReleases.canonical im p s i (raw input)) =
      some (NestedFrames.project (RecursiveCleanup.repeatValue RecursiveCleanup.canonical
        im.base.number.grammar p s.state.input i ⟨input,[]⟩)) := by
  unfold run RecursiveCleanup.repeatValue
  simp only [grammar_exact im,RecursiveCleanup.Run.prepend,List.nil_append]
  cases input with
  | error e => rfl
  | ok base =>
    simp only [raw,Except.mapError,show Repetition.canonical.atom = ⟨4,5⟩ from rfl,
      Repetition.resumed_pair, beq_self_eq_true,guard,ite_true, Bind.bind,quantifier_exact]
    cases result : Repetition.quant Repetition.canonical p s.state.input base.next with
    | error e => rfl
    | ok value =>
      cases value with
      | none => cases nextChar s.state.input base.next <;> rfl
      | some bound =>
        dsimp only [Pure.pure,Option.bind]
        have exactRun := bounds_exact im s i base bound
        have release (e : Fault) :
            RecursiveCleanup.returning s.state.input i (.error e : Result Parsed)
              (RecursiveCleanup.leave RecursiveCleanup.canonical.repeatFinish 58
                (some ⟨.repeatAtom,1⟩)) = ⟨.error e,[⟨.drop,60,⟨.repeatAtom,1⟩⟩]⟩ := rfl
        cases suffix : Repetition.suffix Repetition.canonical s.state.input bound.next <;>
          simpa only [suffix,release,NestedFrames.project,raw,Except.mapError] using exactRun

theorem lift_exact {program : Program} (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat)
    (child : NestedFrames.Attempt) (prior : RecursiveCleanup.Run Parsed)
    (erased : NestedFrames.erase child = some (NestedFrames.project prior)) :
    NestedFrames.erase (lift program im p s i child) =
      some (NestedFrames.project (RecursiveCleanup.repeatValue RecursiveCleanup.canonical
        im.base.number.grammar p s.state.input i prior)) := by
  rcases (ParserReleases.decode_exact decoded).1 with rfl
  obtain ⟨log, ran⟩ := NestedFrames.obtain_run child prior erased
  rw [ran]
  rcases prior with ⟨input,events⟩
  have exactRun := run_exact im p s i input
  unfold view at exactRun
  cases run₀ : run ParserReleases.canonical im p s i (raw input) with
  | none => simp [run₀] at exactRun
  | some pair =>
    rcases pair with ⟨answer,event⟩
    rw [run₀] at exactRun
    change some (answer,localHistory event) = _ at exactRun
    obtain ⟨out,history⟩ := Prod.mk.inj (Option.some.inj exactRun)
    simp only [lift, NestedFrames.project, Bind.bind,Option.bind_some,run₀,NestedFrames.erase,
      NestedFrames.Trace.join] at out history ⊢
    rw [out,history]
    rfl

end RegexRel.SourceMatch.Trust.QuantFrames
