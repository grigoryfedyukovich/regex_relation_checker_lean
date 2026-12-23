module

public import RegexRel.SourceRelation.Checked.TextPreparation
public import RegexRel.SourceRelation.Checked.CallerReport

/-! The reached frontend-error paths execute the derived error-kind equality,
the concrete From conversion, the return constructor and logical owner
cleanup. The unsupported arm records the diagnostic input of its Report
construction call. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.FrontendReturn

open SourceMatch
open RelationModel (Request)
open MatchRelA4Unsupported (FrontendError ErrorKind)

structure Comparator where
  leftTag : Nat
  leftInput : Nat
  rightTag : Nat
  rightInput : Nat
  first : Nat
  second : Nat
  argument : Nat
  deriving DecidableEq, Repr

def Comparator.canonical : Comparator := ⟨3, 1, 4, 2, 3, 4, 1⟩

def Comparator.read (rows : Array String) : Option Comparator := do
  let [leftTag, leftInput, rightTag, rightInput, first, second, argument] ← CallRoute.lines rows [
    (52975, "fn parser::<impl at src/parser.rs:7:34: 7:43>::eq(_1: &FrontendErrorKind, _2: &FrontendErrorKind) -> bool {"),
    (52982, "    bb0: {"),
    (52983, "        _§ = discriminant((*_§));"),
    (52984, "        _§ = discriminant((*_§));"),
    (52985, "        _0 = Eq(move _§, move _§);"),
    (52986, "        return;"),
    (5910, "fn analysis::<impl at src/analysis.rs:56:13: 56:17>::from(_1: FrontendError) -> AnalyzeError {"),
    (5914, "    bb0: {"),
    (5915, "        _0 = AnalyzeError::Input(copy _§);"),
    (5916, "        return;")] | none
  return ⟨leftTag, leftInput, rightTag, rightInput, first, second, argument⟩

structure ReturnCode where
  comparator : Comparator
  regex : ErrorKind
  left : ErrorKind
  right : ErrorKind
  unaryJoin : Nat
  leftJoin : Nat
  rightJoin : Nat
  leftTree : Nat
  deriving DecidableEq

def ReturnCode.canonical : ReturnCode :=
  ⟨Comparator.canonical, .unsupported, .unsupported, .unsupported, 34, 61, 60, 19⟩

def kindAt (rows : Array String) (line : Nat) : Option ErrorKind := do
  match ← rows[line - 1]? with
  | "        _1 = FrontendErrorKind::Syntax;" => some .syntax
  | "        _1 = FrontendErrorKind::Unsupported;" => some .unsupported
  | _ => none

def ReturnCode.read (mir : String) : Option ReturnCode := do
  let rows := (Artifact.rows mir).toArray
  let comparator ← Comparator.read rows
  let [unaryOk, unaryErr, leftOk, leftErr, rightOk, rightErr, leftTree, target] ←
    CallRoute.lines rows [
      (11410, "const analyze_empty_with_backend::promoted[0]: &FrontendErrorKind = {"),
      (11416, "        _0 = &_1;"),
      (11417, "        return;"),
      (11135, "const analyze_binary_with_backend::promoted[0]: &FrontendErrorKind = {"),
      (11141, "        _0 = &_1;"),
      (11142, "        return;"),
      (11146, "const analyze_binary_with_backend::promoted[1]: &FrontendErrorKind = {"),
      (11152, "        _0 = &_1;"),
      (11153, "        return;"),
      (74531, "        _9 = move ((_6 as Err).0: parser::FrontendError);"),
      (74533, "        _16 = const \"regex\";"),
      (74539, "        _19 = move ((_6 as Err).0: parser::FrontendError);"),
      (74540, "        _20 = <FrontendError as Into<AnalyzeError>>::into(copy _19) -> [return: bb11, unwind unreachable];"),
      (74544, "        _14 = unsupported_report(move _15, move _16, copy _9, copy _2, move _17, copy _3) -> [return: bb10, unwind unreachable];"),
      (74548, "        _0 = Result::<report::Report, AnalyzeError>::Ok(move _14);"),
      (74549, "        goto -> bb§;"),
      (74553, "        _0 = Result::<report::Report, AnalyzeError>::Err(move _20);"),
      (74554, "        goto -> bb§;"),
      (74677, "    bb34: {"),
      (74678, "        return;"),
      (74110, "        _23 = move ((_20 as Err).0: parser::FrontendError);"),
      (74111, "        _29 = const \"left\";"),
      (74117, "        _32 = move ((_20 as Err).0: parser::FrontendError);"),
      (74118, "        _33 = <FrontendError as Into<AnalyzeError>>::into(copy _32) -> [return: bb20, unwind unreachable];"),
      (74122, "        _28 = unsupported_report(copy _1, move _29, copy _23, copy _4, move _30, copy _5) -> [return: bb19, unwind unreachable];"),
      (74126, "        _0 = Result::<report::Report, AnalyzeError>::Ok(move _28);"),
      (74127, "        goto -> bb§;"),
      (74131, "        _0 = Result::<report::Report, AnalyzeError>::Err(move _33);"),
      (74132, "        goto -> bb§;"),
      (74159, "        _38 = move ((_35 as Err).0: parser::FrontendError);"),
      (74160, "        _44 = const \"right\";"),
      (74166, "        _47 = move ((_35 as Err).0: parser::FrontendError);"),
      (74167, "        _48 = <FrontendError as Into<AnalyzeError>>::into(copy _47) -> [return: bb29, unwind unreachable];"),
      (74171, "        _43 = unsupported_report(copy _1, move _44, copy _38, copy _4, move _45, copy _5) -> [return: bb28, unwind unreachable];"),
      (74175, "        _0 = Result::<report::Report, AnalyzeError>::Ok(move _43);"),
      (74176, "        goto -> bb§;"),
      (74180, "        _0 = Result::<report::Report, AnalyzeError>::Err(move _48);"),
      (74181, "        goto -> bb§;"),
      (74349, "    bb60: {"),
      (74350, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (74353, "    bb61: {"),
      (74354, "        return;")] | none
  guard (unaryOk == unaryErr && leftOk == leftErr && rightOk == rightErr && target == 61)
  return ⟨comparator, ← kindAt rows 11415, ← kindAt rows 11140, ← kindAt rows 11151,
    unaryOk, leftOk, rightOk, leftTree⟩

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin}

structure Image (pg : CommandTrace.Program pin) where
  preparation : TextPreparation.Image pg
  code : ReturnCode
  decoded : ReturnCode.read pin.mir = some code
  exactCode : code = ReturnCode.canonical

def load (p : TextPreparation.Image pg) : Option (Image pg) :=
  match h : ReturnCode.read pin.mir with
  | none => none
  | some code => if exactCode : code = ReturnCode.canonical then some ⟨p, code, h, exactCode⟩ else none

def tag : ErrorKind → Nat
  | .syntax => 0
  | .unsupported => 1

def Comparator.run (code : Comparator) (a b : ErrorKind) : Option Bool := do
  let arg : Nat → Option ErrorKind
    | 1 => some a
    | 2 => some b
    | _ => none
  let first := tag (← arg code.leftInput)
  let second := tag (← arg code.rightInput)
  let read := fun dst => if dst = code.leftTag then some first
    else if dst = code.rightTag then some second else none
  return (← read code.first) == (← read code.second)

def Comparator.convert (code : Comparator) (side : Side) (e : FrontendError) : Option FrontendFailure :=
  if code.argument = 1 then some (.input side e) else none

inductive ResultArm where
  | inputError
  | unsupportedReport
  deriving DecidableEq, Repr

structure Diagnostic where
  output : FrontendFailure
  result : ResultArm
  released : List Nat
  returnedAt : Nat

def ResultArm.forKind (kind : ErrorKind) : ResultArm :=
  if kind = .unsupported then .unsupportedReport else .inputError

def ReturnCode.resume (code : ReturnCode) (side : Side) (error : FrontendError) :
    Option Diagnostic := do
  let (literal, join) := match side with
    | .regex => (code.regex, code.unaryJoin)
    | .left => (code.left, code.leftJoin)
    | .right => (code.right, code.rightJoin)
  let unsupported ← code.comparator.run error.kind literal
  let (output, arm) ←
    if unsupported then some (FrontendFailure.unsupported side error, ResultArm.unsupportedReport)
    else (code.comparator.convert side error).map (·, ResultArm.inputError)
  match join, side with
  | 34, .regex => return ⟨output, arm, [], 34⟩
  | 61, .left => return ⟨output, arm, [], 61⟩
  | 60, .right =>
    let owners := [(19, ())]
    let () ← owners.lookup code.leftTree
    let surviving := owners.filter (fun (slot, _) => slot != code.leftTree)
    guard surviving.isEmpty
    return ⟨output, arm, [code.leftTree], 61⟩
  | _, _ => none

def released : Side → List Nat
  | .right => [19]
  | _ => []

def returnBlock : Side → Nat
  | .regex => 34
  | _ => 61

theorem resume_exact (p : Image pg) (side : Side) (e : FrontendError) :
    p.code.resume side e = some ⟨frontendFailure side e, ResultArm.forKind e.kind,
      released side, returnBlock side⟩ := by
  rw [p.exactCode]
  obtain ⟨kind, _, _, _⟩ := e
  cases kind <;> cases side <;> rfl

def recheck (p : Image pg) : FrontendFailure → Option Diagnostic
  | .input side e | .unsupported side e => p.code.resume side e

theorem recheck_exact (p : Image pg) (side : Side) (e : FrontendError) :
    recheck p (frontendFailure side e) = some ⟨frontendFailure side e, ResultArm.forKind e.kind,
      released side, returnBlock side⟩ := by
  unfold frontendFailure
  split <;> unfold recheck <;> simpa [frontendFailure, *] using resume_exact p side e

def run (p : Image pg) (ctx : Canonical.Context) (viaCLI : Bool) (x : Request) :
    Option (Except Diagnostic TextPreparation.Ready) := do
  match ← TextPreparation.run p.preparation ctx.route ctx.cfg ctx.first viaCLI x with
  | .ok prepared => return .ok prepared
  | .error failed => (recheck p failed).map Except.error

theorem first_error (p : Image pg) (ctx : Canonical.Context) (viaCLI : Bool)
    (kind : RustSearchMachine.ProductQuery) (left right : String)
    (width : left.utf8ByteSize < 2^64) (e : FrontendError)
    (h : SourceMatch.Parse.run ctx.cfg left = .error e) :
    run p ctx viaCLI (.pair kind left right) = some (.error
      ⟨frontendFailure .left e, ResultArm.forKind e.kind, [], 61⟩) := by
  simp only [run, TextPreparation.first_error p.preparation ctx.route ctx.cfg ctx.first viaCLI
    kind left right ctx.accepted width e h, Bind.bind, Option.bind_some, recheck_exact]
  rfl

theorem second_error (p : Image pg) (ctx : Canonical.Context) (viaCLI : Bool)
    (kind : RustSearchMachine.ProductQuery) (left right : String)
    (width : Observed.InRange (.pair kind left right)) (pinned : ctx.pin = pin)
    (tree : RustParserRecursive.Parsed) (e : FrontendError)
    (parsed : SourceMatch.Parse.run ctx.cfg left = .ok tree)
    (h : SourceMatch.Parse.run ctx.cfg right = .error e) :
    run p ctx viaCLI (.pair kind left right) = some (.error
      ⟨frontendFailure .right e, ResultArm.forKind e.kind, [19], 61⟩) := by
  simp only [run, TextPreparation.second_error p.preparation ctx viaCLI kind left right width
    pinned tree e parsed h, Bind.bind, Option.bind_some, recheck_exact]
  rfl

theorem unary_error (p : Image pg) (ctx : Canonical.Context) (viaCLI : Bool)
    (text : String) (width : Observed.InRange (.empty text)) (pinned : ctx.pin = pin)
    (e : FrontendError) (h : SourceMatch.Parse.run ctx.cfg text = .error e) :
    run p ctx viaCLI (.empty text) = some (.error
      ⟨frontendFailure .regex e, ResultArm.forKind e.kind, [], 34⟩) := by
  rw [run, TextPreparation.run_exact p.preparation ctx viaCLI _ width pinned]
  simp [TextPreparation.readSource, h, Except.map, Except.mapError, recheck_exact, released,
    returnBlock]

theorem original_error (cfg : MatchRelG3RawNfa.NativeConfig) (x : Request)
    {failed : FrontendFailure} (h : TextPreparation.readSource cfg x = .error failed) :
    ∃ side e, frontendFailure side e = failed := by
  cases x with
  | empty t =>
    cases parsed : Parse.run cfg t with
    | error e =>
      exact ⟨.regex, e, by simpa [TextPreparation.readSource, parsed, Except.map, Except.mapError] using h⟩
    | ok tree => simp [TextPreparation.readSource, parsed, Except.map, Except.mapError] at h
  | pair k l r =>
    cases parsed : Parse.run cfg l with
    | error e =>
      exact ⟨.left, e, by
        rw [TextPreparation.readSource, left_failure_precedes cfg l r e parsed] at h
        exact Except.error.inj h⟩
    | ok a =>
      cases next : Parse.run cfg r with
      | error e =>
        exact ⟨.right, e, by
          rw [TextPreparation.readSource, right_failure_follows cfg l r a e parsed next] at h
          exact Except.error.inj h⟩
      | ok b =>
        rw [TextPreparation.readSource, (parse_pair_ok cfg l r a b).mpr ⟨parsed, next⟩] at h
        simp [Except.map] at h

theorem projects (p : Image pg) (ctx : Canonical.Context) (viaCLI : Bool) (x : Request)
    (width : Observed.InRange x) (pinned : ctx.pin = pin) :
    (run p ctx viaCLI x).map (Except.mapError Diagnostic.output) =
      TextPreparation.run p.preparation ctx.route ctx.cfg ctx.first viaCLI x := by
  unfold run
  rw [TextPreparation.run_exact p.preparation ctx viaCLI x width pinned]
  cases h : TextPreparation.readSource ctx.cfg x with
  | error e =>
    obtain ⟨side, error, rfl⟩ := original_error _ _ h
    simp only [Bind.bind, Option.bind_some, recheck_exact, Option.map_some]
    rfl
  | ok q =>
    cases built : RegexAbsenceCertificate.prepare ctx.first q with
    | none => simp [built]
    | some graph =>
      cases safe : Resource.prepareCheck ctx.cfg.cap.toNat graph <;>
        simp [built, guard, safe, Except.mapError]

/-- The diagnostic returned by the checked caller selects the original
unsupported Report constructor or the syntax error. The observed clock
belongs to this diagnostic's reached sites. -/
def returnEarly (p : Image pg) (ctx : Canonical.Context)
    (clock : FailureTrace.Program ctx.pin) (report : CallerReport.Image pin.mir pg.cli)
    (viaCLI : Bool) (x : Request) (json : Bool) (readings : List ClockSites.Reading) :
    Option CallerReport.EarlyReturn := do
  let .error failed ← run p ctx viaCLI x | none
  let timing ← FailureTrace.read clock json failed.output readings
  CallerReport.early report viaCLI ctx.cfg.settings x timing.parse failed.output

theorem return_early_exact (p : Image pg) (ctx : Canonical.Context)
    (clock : FailureTrace.Program ctx.pin) (report : CallerReport.Image pin.mir pg.cli)
    (viaCLI : Bool) (x : Request) (json : Bool) (readings : List ClockSites.Reading)
    {failed : Diagnostic} {timing : Delivery.Elapsed}
    (checked : run p ctx viaCLI x = some (.error failed))
    (observed : FailureTrace.ObservedTime failed.output readings timing) :
    returnEarly p ctx clock report viaCLI x json readings =
      some (CallerReport.expectedEarly x ctx.cfg.settings timing.parse failed.output) := by
  simp only [returnEarly, checked, Bind.bind, Option.bind_some,
    (FailureTrace.read_iff clock json).mpr observed, CallerReport.early_exact _ _ _ _ _
      (CallerReport.parse_fits observed), CallerReport.expectedEarly]

end RegexRel.SourceRelation.Checked.FrontendReturn
