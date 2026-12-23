module

public import RegexRel.SourceMatch.Trust.ForwardMatch
public import RegexRel.SourceMatch.Trust.LeafDotFrames

/-! Interpret the analyzer's early exits from an observed parser error.
The promoted kind and the derived equality body select the error arm.
The syntax arm wraps the original payload through the emitted From
constructor. The unsupported arm sends that payload to the decoded
report constructor with the input tag and measured parse duration. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafAnalyzeReturns

open LeafDotFrames (fields)
open MatchRelA4BaseReport (Block)
open MatchRelA4Unsupported (ErrorKind FrontendError)
open MatchRelG3Analyze (Cleanup)
open MatchRelG3CliControl (AnalysisError)
open MatchRelG3Lift (Out Wire)
open MatchRelG3RawNfa (NativeConfig)
open PublicMatchExecution (ImageText)
open PublicPin (Body pin5910 pin15145 pin16017 pin52975)
open MatchRoute (analyzeBody)

structure Code where
  parseError : Nat
  compareReturn : Nat
  ordinary : Nat
  unsupported : Nat
  compareTo : ErrorKind
  label : String
  timedReturn : Nat
  reportReturn : Nat
  inputReturn : Nat
  reportExit : Nat
  inputExit : Nat
  deriving DecidableEq

def canonical : Code := ⟨4,6,8,7,.unsupported,"regex",9,10,11,34,34⟩

def readPromoted (blocks : List PublicPin.Block) : Option ErrorKind := do
  let [b] := blocks | none
  guard (b.terminator == "return;")
  let [value,borrow] := b.statements | none
  guard (borrow == "_0 = &_1;")
  if value == "_1 = FrontendErrorKind::Unsupported;" then return .unsupported
  if value == "_1 = FrontendErrorKind::Syntax;" then return .syntax
  none

def checkEquality (blocks : List PublicPin.Block) : Bool :=
  match blocks with
  | [b] => b.terminator == "return;" && b.statements ==
      ["_3 = discriminant((*_1));", "_4 = discriminant((*_2));", "_0 = Eq(move _3, move _4);"]
  | _ => false

def checkInput (blocks : List PublicPin.Block) : Bool :=
  match blocks with
  | [b] => b.terminator == "return;" && b.statements == ["_0 = AnalyzeError::Input(copy _1);"]
  | _ => false

def readArm (body promoted eqBody fromBody : List PublicPin.Block) : Option Code := do
  guard (checkEquality eqBody && checkInput fromBody)
  let kind ← readPromoted promoted
  let discriminant ← body[2]?
  let [readResult] := discriminant.statements | none
  guard (readResult == "_8 = discriminant(_7);")
  let [parseError] ← fields discriminant.terminator
    "switchInt(move _8) -> [0: bb5, 1: bb§, otherwise: bb3];" | none
  let cmp ← body[parseError]?
  guard (cmp.statements ==
    ["_11 = &((_7 as Err).0: parser::FrontendError);", "_13 = &((*_11).0: parser::FrontendErrorKind);",
     "_14 = const analysis::analyze_match_with_backend::promoted[0];"])
  let [compareReturn] ← fields cmp.terminator
    "_12 = <FrontendErrorKind as PartialEq>::eq(move _13, move _14) -> [return: bb§, unwind unreachable];" | none
  let branch ← body[compareReturn]?
  let [] := branch.statements | none
  let [ordinary,unsupported] ← fields branch.terminator
    "switchInt(move _12) -> [0: bb§, otherwise: bb§];" | none
  let timed ← body[unsupported]?
  let [taken,query,tag,stamp] := timed.statements | none
  guard (taken == "_10 = move ((_7 as Err).0: parser::FrontendError);" &&
    query == "_16 = Query::Match;" && stamp == "_19 = &_5;")
  let label ← between "_17 = const \"" "\";" tag
  let [timedReturn] ← fields timed.terminator
    "_18 = Instant::elapsed(move _19) -> [return: bb§, unwind unreachable];" | none
  let reportCall ← body[timedReturn]?
  let [] := reportCall.statements | none
  let [reportReturn] ← fields reportCall.terminator
    "_15 = unsupported_report(move _16, move _17, copy _10, copy _3, move _18, copy _4) -> [return: bb§, unwind unreachable];" | none
  let inputCall ← body[ordinary]?
  guard (inputCall.statements == ["_20 = move ((_7 as Err).0: parser::FrontendError);"])
  let [inputReturn] ← fields inputCall.terminator
    "_21 = <FrontendError as Into<AnalyzeError>>::into(copy _20) -> [return: bb§, unwind unreachable];" | none
  let report ← body[reportReturn]?
  let input ← body[inputReturn]?
  guard (report.statements == ["_0 = Result::<report::Report, AnalyzeError>::Ok(move _15);"] &&
    input.statements == ["_0 = Result::<report::Report, AnalyzeError>::Err(move _21);"])
  let [reportExit] ← fields report.terminator "goto -> bb§;" | none
  let [inputExit] ← fields input.terminator "goto -> bb§;" | none
  let [] := (← body[reportExit]?).statements | none
  let [] := (← body[inputExit]?).statements | none
  guard ((← body[reportExit]?).terminator == "return;" && (← body[inputExit]?).terminator == "return;")
  return ⟨parseError,compareReturn,ordinary,unsupported,kind,label,timedReturn,reportReturn,
    inputReturn,reportExit,inputExit⟩

open MatchRelA4BaseReport (Assignment Operand Terminator)

def readOperand (text : String) : Option Operand := do
  if starts text "copy (" || starts text "&(" then
    let [source,projection] := splitTokens text "." | none
    let [_,reg] := splitTokens source "_" | none
    let digits := fun (str : String) => natural (String.ofList (str.toList.takeWhile Char.isDigit))
    return .field (← digits reg) (← digits projection)
  if let some reg := stripPrefix "copy " text <|> stripPrefix "move " text then
    return .reg (← localIndex reg)
  if let some literal := between "const \"" "\"" text then
    return .literal (.text literal)
  if text == "const 0_usize" then return .literal (.number 0)
  if text == "Verdict::Unsupported" then return .literal (.status .unsupported)
  if (stripSuffix ">::None" text).isSome then return .literal .absent
  none

def memberValue : List Char → Option (List Char)
  | ':' :: ' ' :: rest => some rest
  | _ :: rest => memberValue rest
  | [] => none

def readMember (text : String) : Option Operand := do
  readOperand (String.ofList (← memberValue text.toList))

def readAssignment (text : String) : Option Assignment := do
  let [left,right] := splitTokens (← stripSuffix ";" text) " = " | none
  let dst ← localIndex left
  if let some bare := stripPrefix "&_" right then return .borrow dst (← natural bare)
  if let some bare := stripPrefix "&mut _" right then return .borrow dst (← natural bare)
  if let [_,members] := splitTokens right " { " then
    let members ← stripSuffix " }" members
    return .aggregate dst (← (splitTokens members ", ").mapM readMember)
  if let [_,value] := splitTokens right ">::Some(" then
    let value ← stripSuffix ")" value
    return .aggregate dst [← readOperand value]
  return .read dst (← readOperand right)

def readExit (text : String) : Option Terminator := do
  if text == "return;" then return .ret
  let [op,dest] := splitTokens (← stripSuffix ", unwind unreachable];" text) ") -> [return: bb" | none
  let next ← natural dest
  let [reg,invocation] := splitTokens op " = " | none
  let [callee,args] := splitTokens invocation "(" | none
  let argv := if args.isEmpty then [] else splitTokens args ", "
  return .call (← localIndex reg) (← MatchRoute.Constructors.method callee)
    (← argv.mapM readOperand) next

def readReportBlock (block : PublicPin.Block) : Option Block := do
  return ⟨← block.statements.mapM readAssignment, ← readExit block.terminator⟩

def readReport (blocks : List PublicPin.Block) : Option (List Block) :=
  blocks.mapM readReportBlock

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem report_decoded : readReport pin16017.blocks = some MatchRelA4Unsupported.pinnedUnsupported := by
  apply List.mapM_eq_some_iff_forall₂.mpr
  repeat first | apply List.Forall₂.cons | apply List.Forall₂.nil | rfl

def pinned : Option (Code × List Block) := do
  let early ← readArm analyzeBody.blocks pin15145.blocks pin52975.blocks pin5910.blocks
  let report ← readReport pin16017.blocks
  return (early,report)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pinned_exact : pinned = some (canonical, MatchRelA4Unsupported.pinnedUnsupported) := by
  have arm : readArm analyzeBody.blocks pin15145.blocks pin52975.blocks pin5910.blocks =
      some canonical := by decide +kernel
  simp [pinned, arm, report_decoded]

def bodies : List Body := [analyzeBody,pin15145,pin52975,pin5910,pin16017]

def decode (mir : String) : Option (Code × List Block) := do
  let rows := Artifact.rows mir
  guard (bodies.all (·.check rows))
  pinned

def discriminant : ErrorKind → Nat
  | .syntax => 0
  | .unsupported => 1

theorem discriminant_equal (a b : ErrorKind) :
    (discriminant a == discriminant b) = decide (a = b) := by
  cases a <;> cases b <;> decide

inductive NativeError where
  | input (source : FrontendError)
  | internal (message : String)

def NativeError.project : NativeError → AnalysisError
  | .input e => .frontend ⟨(match e.kind with | .syntax => .syntax | .unsupported => .unsupported),
      e.location.start,e.location.stop,e.message,e.hint⟩
  | .internal message => .internal message

structure Receipt where
  output : Except AnalysisError Out × List Cleanup
  blocks : List Nat

def makeUnsupported (program : List Block) (label : String) (time : Public.Time)
    (request : MatchCLI.Request) (error : FrontendError) : Option MatchRelA4Unsupported.DeclinedResult := do
  let cfg := MatchRelA4Unsupported.requestSettings request
  let runtime := MatchRelA4BaseReport.invocationRuntime cfg .automata .forward
  let report ← MatchRelA4Unsupported.runUnsupported program runtime label error cfg time.measured.parsingMs
  let document ← MatchRelA4Unsupported.projectDoc cfg time.measured.renderingMs report
  return ⟨request.pattern,request.subject,report,document⟩

theorem makeUnsupported_exact (label : String) (time : Public.Time) (request : MatchCLI.Request)
    (error : FrontendError) (kind : error.kind = .unsupported) :
    makeUnsupported MatchRelA4Unsupported.pinnedUnsupported label time request error =
      (MatchRelA4Unsupported.rejectResult {MatchRelA4Unsupported.pinnedGate with diagnosticInput := label}
        request time.measured error .automata .forward).toOption := by
  unfold makeUnsupported MatchRelA4Unsupported.rejectResult
  simp only [kind, decide_true, MatchRelA4Unsupported.pinnedGate, ↓reduceIte]
  generalize MatchRelA4Unsupported.runUnsupported _ _ _ _ _ _ = report
  cases report with
  | none => rfl
  | some r =>
    simp only [Bind.bind, Option.bind_some]
    generalize MatchRelA4Unsupported.projectDoc _ _ r = doc
    cases doc <;> rfl

def execute (code : Code) (report : List Block) (time : Public.Time) (cfg : NativeConfig)
    (pattern input : String) (error : FrontendError) : Option Receipt := do
  let scanned := [2,code.parseError,code.compareReturn]
  let unsupported := discriminant error.kind == discriminant code.compareTo
  match (if unsupported then code.unsupported else code.ordinary) with
  | 7 =>
    let out ← makeUnsupported report code.label time (cfg.request pattern input) error
    return ⟨(.ok (.inr out),[]), scanned ++ [7,code.timedReturn,code.reportReturn,code.reportExit]⟩
  | 8 =>
    let wrapped := NativeError.input error
    return ⟨(.error wrapped.project,[]), scanned ++ [8,code.inputReturn,code.inputExit]⟩
  | _ => none

def run (time : Public.Time) (cfg : NativeConfig) (pattern input : String)
    (error : FrontendError) : Option Receipt :=
  pinned.bind fun (c,report) => execute c report time cfg pattern input error

def finish (time : Public.Time) (cfg : NativeConfig) (pattern input : String)
    (error : FrontendError) : Wire :=
  (run time cfg pattern input error).map Receipt.output

theorem finish_exact (time : Public.Time) (cfg : NativeConfig) (pattern input : String) (error : FrontendError) :
    finish time cfg pattern input error = MatchRoute.finish time cfg pattern input (.error error) := by
  unfold finish run
  rw [pinned_exact]
  simp only [Option.bind_some, execute, canonical, discriminant_equal, MatchRoute.finish]
  by_cases kind : error.kind = .unsupported
  · simp only [kind, decide_true, ↓reduceIte]
    rw [makeUnsupported_exact "regex" time (cfg.request pattern input) error kind]
    generalize (MatchRelA4Unsupported.rejectResult _ _ _ _ _ _).toOption = result
    cases result <;> rfl
  · simp only [kind, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

set_option maxRecDepth 8192 in
theorem library_code {mir : String} (image : PublicPin.Image mir.toUTF8 Fix04.PublicPin.pinBodies) :
    decode mir = pinned := by
  have bound14920 := image.read (List.mem_of_getElem? (i := 30) (a := analyzeBody) rfl)
  have bound15145 := image.read (List.mem_of_getElem? (i := 31) (a := pin15145) rfl)
  have bound52975 := image.read (List.mem_of_getElem? (i := 119) (a := pin52975) rfl)
  have bound5910 := image.read (List.mem_of_getElem? (i := 4) (a := pin5910) rfl)
  have bound16017 := image.read (List.mem_of_getElem? (i := 36) (a := pin16017) rfl)
  simp [decode, bodies, guard, PublicPin.Body.check_iff.mpr bound14920,
    PublicPin.Body.check_iff.mpr bound15145, PublicPin.Body.check_iff.mpr bound52975,
    PublicPin.Body.check_iff.mpr bound5910, PublicPin.Body.check_iff.mpr bound16017]

theorem finish_decoded (c : ForwardMatch.Certificate files) (time : Public.Time) (cfg : NativeConfig)
    (pattern input : String) (error : FrontendError) :
    finish time cfg pattern input error =
      ((decode (ImageText c.base.charset)).bind fun (code,report) =>
        execute code report time cfg pattern input error).map Receipt.output := by
  rw [library_code (ForwardMatch.library_image c)]
  rfl

end RegexRel.SourceMatch.Trust.LeafAnalyzeReturns
