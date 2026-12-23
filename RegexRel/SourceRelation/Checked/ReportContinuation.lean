module

public import RegexRel.SourceRelation.Checked.ReportReturn
public import RegexRel.SourceRelation.Checked.CliFix04
public import RegexRel.SourceRelation.Checked.ReceiverSelection

/-! The final relation-analysis continuation consumes the returned Report
or the validator's Internal payload. The direct entry hands the payload
back to its caller. The CLI maps the error before branching and reaches
main's stderr path without ever initializing the publication Report.
The typed Result helpers and an ordinary successful stderr write are
the standard-library contracts used here. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ReportContinuation

open SourceMatch
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure RouteCode where
  success : Nat
  error : Nat
  continued : Nat
  publish : Nat
  residual : Nat
  cleanup : List Nat
  deriving DecidableEq, Repr

def readRoute (rows : Array String) : Option RouteCode := (do
  let [success,error,continued,publish,residual,wrapper,thenArgs,args,thenReturn] ←
    CallRoute.lines rows [
      (17462, "    bb83: {"),
      (17463, "        _101 = Result::<regexrel::Report, AnalyzeError>::map_err::<(u8, std::string::String), fn(AnalyzeError) -> (u8, std::string::String) {render_analysis_error}>(move _102, render_analysis_error) -> [return: bb84, unwind unreachable];"),
      (17467, "        _100 = <Result<regexrel::Report, (u8, std::string::String)> as Try>::branch(move _101) -> [return: bb85, unwind unreachable];"),
      (17471, "        _131 = discriminant(_100);"),
      (17472, "        switchInt(move _131) -> [0: bb§, 1: bb§, otherwise: bb5];"),
      (17475, "    bb86: {"),
      (17476, "        _133 = move ((_100 as Continue).0: regexrel::Report);"),
      (17477, "        _§ = move _133;"),
      (17478, "        _134 = copy (_1.§: bool);"),
      (17482, "    bb87: {"),
      (17483, "        _132 = move ((_100 as Break).0: std::result::Result<!, (u8, std::string::String)>);"),
      (17484, "        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _132) -> [return: bb§, unwind unreachable];"),
      (17734, "    bb136: {"),
      (17735, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (17738, "    bb137: {"),
      (17739, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (17742, "    bb138: {"),
      (17743, "        return;")] | none
  return ⟨success,error,continued,publish,residual,[wrapper,thenArgs,args,thenReturn]⟩)
  <|> (do
    guard ((CliFix04.checkedCode rows.toList 26049).isSome)
    let [success,error,continued,publish,residual,wrapper,thenArgs,args,thenReturn] ←
      CallRoute.lines rows [
      (26880, "    bb83: {"),
      (26881, "        _101 = Result::<regexrel::Report, AnalyzeError>::map_err::<(u8, std::string::String), fn(AnalyzeError) -> (u8, std::string::String) {render_analysis_error}>(move _102, render_analysis_error) -> [return: bb84, unwind unreachable];"),
      (26885, "        _100 = <Result<regexrel::Report, (u8, std::string::String)> as Try>::branch(move _101) -> [return: bb85, unwind unreachable];"),
      (26889, "        _131 = discriminant(_100);"),
      (26890, "        switchInt(move _131) -> [0: bb§, 1: bb§, otherwise: bb5];"),
      (26893, "    bb86: {"),
      (26894, "        _133 = move ((_100 as Continue).0: regexrel::Report);"),
      (26895, "        _§ = move _133;"),
      (26896, "        _134 = copy (_1.§: bool);"),
      (26900, "    bb87: {"),
      (26901, "        _132 = move ((_100 as Break).0: std::result::Result<!, (u8, std::string::String)>);"),
      (26902, "        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _132) -> [return: bb§, unwind unreachable];"),
      (27140, "    bb134: {"),
      (27141, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (27144, "    bb135: {"),
      (27145, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (27148, "    bb136: {"),
      (27149, "        return;")] | none
    return ⟨success,error,continued,publish,residual,[wrapper,thenArgs,args,thenReturn]⟩)

structure ErrorCode where
  internal : Nat
  errorField : Nat
  firstArgument : Nat
  secondArgument : Nat
  exit : UInt8
  cleanup : List Nat
  deriving DecidableEq, Repr

def readError (rows : Array String) : Option ErrorCode := do
  let [internal,errorField,discardVec,thenFormat,firstArgument,secondArgument,
        discardCommand,thenMessage,discardMessage,thenReturn] ← CallRoute.lines rows [
    (19168, "fn render_analysis_error(_1: AnalyzeError) -> (u8, std::string::String) {"),
    (19267, "        _2 = discriminant(_1);"),
    (19268, "        switchInt(move _2) -> [0: bb3, 1: bb§, otherwise: bb1];"),
    (19275, "    bb2: {"),
    (19276, "        _37 = move ((_1 as Internal).§: std::string::String);"),
    (19277, "        _43 = args() -> [return: bb23, unwind unreachable];"),
    (19389, "        _42 = <std::env::Args as Iterator>::map::<std::string::String, {closure@src/main.rs:720:22: 720:27}>(move _43, const ZeroSized: {closure@src/main.rs:720:22: 720:27}) -> [return: bb24, unwind unreachable];"),
    (19393, "        _41 = <std::iter::Map<std::env::Args, {closure@src/main.rs:720:22: 720:27}> as Iterator>::collect::<Vec<std::string::String>>(move _42) -> [return: bb25, unwind unreachable];"),
    (19397, "        _40 = &_41;"),
    (19398, "        _39 = <Vec<std::string::String> as Deref>::deref(move _40) -> [return: bb26, unwind unreachable];"),
    (19402, "        _44 = const \" \";"),
    (19403, "        _38 = std::slice::<impl [std::string::String]>::join::<&str>(copy _39, move _44) -> [return: bb27, unwind unreachable];"),
    (19407, "        drop(_§) -> [return: bb§, unwind unreachable];"),
    (19411, "        _49 = &_37;"),
    (19412, "        _50 = &_38;"),
    (19413, "        _48 = (move _49, move _50);"),
    (19414, "        _61 = no_retag copy (_48.§: &std::string::String);"),
    (19415, "        _52 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _61) -> [return: bb29, unwind unreachable];"),
    (19419, "        _62 = no_retag copy (_48.§: &std::string::String);"),
    (19420, "        _53 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _62) -> [return: bb30, unwind unreachable];"),
    (19424, "        _51 = [move _52, move _53];"),
    (19425, r#"        _54 = const b"\x10internal error: \xc0\x19\nreproduce locally with: \xc0\x15\nno data was uploaded\x00";"#),
    (19426, "        _55 = &_51;"),
    (19427, "        _47 = Arguments::<'_>::new::<68, 2>(move _54, copy _55) -> [return: bb31, unwind unreachable];"),
    (19431, "        _46 = format(move _47) -> [return: bb32, unwind unreachable];"),
    (19435, "        _45 = must_use::<std::string::String>(move _46) -> [return: bb33, unwind unreachable];"),
    (19439, "        _0 = (const INTERNAL_ERROR_EXIT, move _45);"),
    (19440, "        drop(_§) -> [return: bb§, unwind unreachable];"),
    (19444, "        drop(_§) -> [return: bb§, unwind unreachable];"),
    (19448, "        return;"),
    (19482, "fn render_analysis_error::{closure#0}(_1: &mut {closure@src/main.rs:720:22: 720:27}, _2: std::string::String) -> std::string::String {"),
    (19502, "        _6 = &_2;"),
    (19503, "        _5 = (move _6,);"),
    (19504, "        _11 = no_retag copy (_5.0: &std::string::String);"),
    (19505, "        _8 = core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>(copy _11) -> [return: bb1, unwind unreachable];"),
    (19509, "        _7 = [move _8];"),
    (19510, r#"        _9 = const b"\xc0\x00";"#),
    (19511, "        _10 = &_7;"),
    (19512, "        _4 = Arguments::<'_>::new::<2, 1>(move _9, copy _10) -> [return: bb2, unwind unreachable];"),
    (19516, "        _3 = format(move _4) -> [return: bb3, unwind unreachable];"),
    (19520, "        _0 = must_use::<std::string::String>(move _3) -> [return: bb4, unwind unreachable];"),
    (19524, "        drop(_2) -> [return: bb5, unwind unreachable];"),
    (19528, "        return;")] | none
  let exit ← Delivery.readConstant rows.toList "INTERNAL_ERROR_EXIT"
  return ⟨internal,errorField,firstArgument,secondArgument,exit,
    [discardVec,thenFormat,discardCommand,thenMessage,discardMessage,thenReturn]⟩

structure MainCode where
  error : Nat
  codeField : Nat
  messageField : Nat
  cleanup : List Nat
  deriving DecidableEq, Repr

def readMain (rows : Array String) : Option MainCode := (do
  let [error,code,body,message,afterMessage,rewritten,afterRewrite,raw,afterRaw] ←
    CallRoute.lines rows [
      (16388, "fn main() -> ExitCode {"),
      (16539, "        _24 = move _6;"),
      (16540, "        _23 = run(move _24) -> [return: bb16, unwind unreachable];"),
      (16544, "        _25 = discriminant(_23);"),
      (16545, "        switchInt(move _25) -> [0: bb18, 1: bb§, otherwise: bb7];"),
      (16548, "    bb17: {"),
      (16549, "        _27 = copy (((_23 as Err).0: (u8, std::string::String)).§: u8);"),
      (16550, "        _28 = move (((_23 as Err).0: (u8, std::string::String)).§: std::string::String);"),
      (16551, "        _32 = &_28;"),
      (16552, "        _31 = (move _32,);"),
      (16553, "        _38 = no_retag copy (_31.0: &std::string::String);"),
      (16554, "        _34 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _38) -> [return: bb19, unwind unreachable];"),
      (16563, "        _33 = [move _34];"),
      (16564, r#"        _35 = const b"\xc0\x01\n\x00";"#),
      (16565, "        _36 = &_33;"),
      (16566, "        _30 = Arguments::<'_>::new::<4, 1>(move _35, copy _36) -> [return: bb20, unwind unreachable];"),
      (16570, "        _29 = std::io::_eprint(move _30) -> [return: bb21, unwind unreachable];"),
      (16574, "        _0 = <ExitCode as From<u8>>::from(copy _27) -> [return: bb22, unwind unreachable];"),
      (16578, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (16582, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (16586, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (16591, "        switchInt(move _40) -> [1: bb29, 0: bb29, otherwise: bb7];"),
      (16607, "        return;")] | none
  return ⟨error,code,body,[message,afterMessage,rewritten,afterRewrite,raw,afterRaw]⟩)
  <|> (do
    guard ((CliFix04.checkedCode rows.toList 25815).isSome)
    let [error,code,message,body,afterMessage,raw,afterRaw] ← CallRoute.lines rows [
      (25815, r#"fn main() -> ExitCode {"#),
      (25978, r#"        _25 = run(move _26) -> [return: bb19, unwind unreachable];"#),
      (25982, r#"        _27 = discriminant(_25);"#),
      (25983, r#"        switchInt(move _27) -> [0: bb21, 1: bb§, otherwise: bb5];"#),
      (25986, r#"    bb20: {"#),
      (25987, r#"        _29 = copy (((_25 as Err).0: (u8, std::string::String)).§: u8);"#),
      (25988, r#"        _30 = move (((_25 as Err).0: (u8, std::string::String)).§: std::string::String);"#),
      (25989, r#"        _34 = &_30;"#),
      (25990, r#"        _33 = (move _34,);"#),
      (25991, r#"        _40 = no_retag copy (_33.0: &std::string::String);"#),
      (25992, r#"        _36 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _40) -> [return: bb22, unwind unreachable];"#),
      (26001, r#"        _35 = [move _36];"#),
      (26002, r#"        _37 = const b"\xc0\x01\n\x00";"#),
      (26003, r#"        _38 = &_35;"#),
      (26004, r#"        _32 = Arguments::<'_>::new::<4, 1>(move _37, copy _38) -> [return: bb23, unwind unreachable];"#),
      (26008, r#"        _31 = std::io::_eprint(move _32) -> [return: bb24, unwind unreachable];"#),
      (26012, r#"        _0 = <ExitCode as From<u8>>::from(copy _29) -> [return: bb25, unwind unreachable];"#),
      (26016, r#"        drop(_§) -> [return: bb§, unwind unreachable];"#),
      (26020, r#"        drop(_§) -> [return: bb§, unwind unreachable];"#),
      (26037, r#"        return;"#)] | none
    return ⟨error,code,message,[body,afterMessage,raw,afterRaw]⟩)

structure Code where
  route : RouteCode
  diagnostic : ErrorCode
  main : MainCode
  deriving DecidableEq, Repr

def canonical : Code :=
  ⟨⟨86,87,99,6,136,[94,137,1,138]⟩,
    ⟨2,0,0,1,3,[41,28,38,34,37,35]⟩,
    ⟨17,0,1,[28,23,3,24,1,25]⟩⟩

def canonical04 : Code :=
  ⟨⟨86,87,99,6,134,[94,135,1,136]⟩, canonical.diagnostic,
    ⟨20,0,1,[30,26,1,27]⟩⟩

def read (cli : String) : Option Code := do
  let rows := (Artifact.rows cli).toArray
  return ⟨← readRoute rows, ← readError rows, ← readMain rows⟩

structure Image (mir cli : String) where
  returns : ReportReturn.Image mir cli
  accessor : ReceiverSelection.Image mir cli
  code : Code
  readCode : read cli = some code
  exactCode : code = canonical ∨ code = canonical04

def decode (mir cli : String) : Option (Image mir cli) :=
  match h : read cli with
  | none => none
  | some code =>
    if exactCode : code = canonical ∨ code = canonical04 then do
      let returns ← ReportReturn.decode mir cli
      let accessor ← ReceiverSelection.load returns.outcome.dispatch
      return ⟨returns,accessor,code,h,exactCode⟩
    else none

/-- The completed effect of the AnalysisError formatter. The two Display
arguments are independently selected by the captured reborrow fields. -/
def renderInternal (code : ErrorCode) (args : List String) (message : String) :
    Option (UInt8 × String) := do
  guard (code.internal == 2 && code.errorField == 0)
  let reproduction := String.intercalate " " (MatchRelG3Diagnostic.debugArgs args)
  let operands := [message,reproduction]
  let first ← operands[code.firstArgument]?
  let second ← operands[code.secondArgument]?
  guard (CallRoute.release [41,38,37] [28,34,35] code.cleanup)
  return (code.exit, "internal error: " ++ first ++ "\nreproduce locally with: " ++ second ++
    "\nno data was uploaded")

def mainError (code : MainCode) (header : ByteArray) (err : UInt8 × String) :
    Option Delivery.Seen := do
  guard (code.codeField == 0 && code.messageField == 1)
  guard ((code.error == 17 && CallRoute.release [28,3,1] [23,24,25] code.cleanup) ||
    (code.error == 20 && CallRoute.release [30,1] [26,27] code.cleanup))
  return ⟨.exit err.1, header, (err.2 ++ "\n").toUTF8⟩

inductive Exit where
  | direct (result : Except String (BackendReport × AuxRoute.ReportFields))
  | publish (reply : BackendReport) (fields : AuxRoute.ReportFields) (owner : Nat)
  | terminate (seen : Delivery.Seen)

/-- An error finishes the CLI before a Report owner exists. The run
frame therefore has two live owners to release on that edge. -/
def handoff (code : Code) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (returned : ReportReturn.Returned) : Option Exit :=
  if !viaCLI then
    some (.direct (match returned with
      | .report reply fields => .ok (reply,fields)
      | .internal _ diagnostic => .error diagnostic))
  else
    match returned with
    | .report reply fields => do
      guard (code.route.success == 86 && code.route.publish == 6)
      return .publish reply fields code.route.continued
    | .internal _ diagnostic => do
      guard (code.route.error == 87 && (code.route.residual == 136 || code.route.residual == 134))
      let err ← renderInternal code.diagnostic args diagnostic
      guard (CallRoute.release [94,1] [137,138] code.route.cleanup ||
        CallRoute.release [94,1] [135,136] code.route.cleanup)
      return .terminate (← mainError code.main header err)

def run {mir cli : String} (image : Image mir cli) (viaCLI : Bool) (header : ByteArray)
    (args : List String) (x : Request) (cfg : MatchJSON.Settings) (built : Prepared)
    (raw : BackendReport) (times : MatchJSON.Phases) : Option Exit := do
  let _ ← ReceiverSelection.atReport image.accessor viaCLI x
  let returned ← ReportReturn.run image.returns viaCLI x cfg built raw times
  handoff image.code viaCLI header args returned

def measured {mir cli : String} (image : Image mir cli) (viaCLI : Bool) (header : ByteArray)
    (args : List String) (x : Request) (cfg : MatchJSON.Settings) (built : Prepared)
    (timed : Clock.Result built.query) : Option Exit := do
  let _ ← ReceiverSelection.atReport image.accessor viaCLI x
  let returned ← ReportReturn.measured image.returns viaCLI x cfg built timed
  handoff image.code viaCLI header args returned

def stderr (args : List String) (message : String) : ByteArray :=
  (("internal error: " ++ message ++ "\nreproduce locally with: " ++
    String.intercalate " " (MatchRelG3Diagnostic.debugArgs args) ++ "\nno data was uploaded") ++ "\n").toUTF8

theorem accepted_report_owner {mir cli : String} (image : Image mir cli)
    (header : ByteArray) (args : List String) (reply : BackendReport) (fields : AuxRoute.ReportFields) :
    handoff image.code false header args (.report reply fields) = some (.direct (.ok (reply,fields))) ∧
    handoff image.code true header args (.report reply fields) = some (.publish reply fields 99) := by
  rcases image.exactCode with same | same <;> rw [same] <;> exact ⟨rfl,rfl⟩

theorem rejected_report_error {mir cli : String} (image : Image mir cli)
    (header : ByteArray) (args : List String) (word message : String) :
    handoff image.code false header args (.internal word message) = some (.direct (.error message)) ∧
    handoff image.code true header args (.internal word message) =
      some (.terminate ⟨.exit 3,header,stderr args message⟩) := by
  rcases image.exactCode with same | same <;> rw [same] <;> exact ⟨rfl,rfl⟩

theorem error_cleanup_exact {mir cli : String} (image : Image mir cli) :
    CallRoute.release [41,38,37] [28,34,35] image.code.diagnostic.cleanup = true ∧
    (CallRoute.release [94,1] [137,138] image.code.route.cleanup = true ∨
      CallRoute.release [94,1] [135,136] image.code.route.cleanup = true) ∧
    (CallRoute.release [28,3,1] [23,24,25] image.code.main.cleanup = true ∨
      CallRoute.release [30,1] [26,27] image.code.main.cleanup = true) := by
  rcases image.exactCode with same | same <;> rw [same]
  · exact ⟨rfl, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inr rfl, Or.inr rfl⟩

theorem rejected_caller {mir cli : String} (image : Image mir cli)
    (header : ByteArray) (args : List String) (x : Request) (cfg : MatchJSON.Settings)
    (built : Prepared) (raw : BackendReport) (times : MatchJSON.Phases)
    {word message : String}
    (returned : ∀ viaCLI, ReportReturn.run image.returns viaCLI x cfg built raw times =
      some (.internal word message)) :
    run image false header args x cfg built raw times = some (.direct (.error message)) ∧
    run image true header args x cfg built raw times =
      some (.terminate ⟨.exit 3,header,stderr args message⟩) := by
  simpa only [run,ReceiverSelection.at_report,returned,Bind.bind,Option.bind_some] using rejected_report_error image header args word message

theorem rejected_witness {mir cli : String} (image : Image mir cli)
    (header : ByteArray) (args : List String) (x : Request) (cfg : MatchJSON.Settings)
    (built : Prepared) (raw : BackendReport) (times : MatchJSON.Phases)
    {res : RustNfaArena.Resources} {input : RegexScalarCodec.QueryInput}
    {word : String} {trace : WitnessReplay.Trace}
    (prepared : RegexAbsenceCertificate.prepare res input = some built)
    (fits : AuxRoute.baseTotal times < 2^128)
    (present : (OutcomeReport.model x cfg built raw times).witness.map (·.value) = some word)
    (replayed : OriginalValidation.execute image.returns.validator built
      {raw with witness := (OutcomeReport.model x cfg built raw times).witness.map (·.value)} =
        some trace)
    (invalid : RustSearchWitness.decode word ∉ RegexAbsenceCertificate.counterexampleLanguage input) :
    ∃ message, trace.diagnostic = some message ∧
      run image false header args x cfg built raw times = some (.direct (.error message)) ∧
      run image true header args x cfg built raw times =
        some (.terminate ⟨.exit 3,header,stderr args message⟩) := by
  let fields := OutcomeReport.model x cfg built raw times
  let draft := {raw with witness := fields.witness.map MatchReport.Evidence.value}
  have present' : draft.witness = some word := present
  have invalid' := (OriginalValidation.classified image.returns.validator prepared present' replayed).2.2.2.1.mpr invalid
  obtain ⟨message,diagnostic,returned⟩ :=
    ReportReturn.rejected_return image.returns x fields times built draft present' replayed invalid'
  have same : image.returns.code.forRequest x = ReportReturn.expected.unary := by
    rw [image.returns.codeExact]
    cases x <;> rfl
  refine ⟨message,diagnostic,rejected_caller image header args x cfg built raw times (word := word) ?_⟩
  intro viaCLI
  rw [ReportReturn.run_exact image.returns viaCLI x cfg built raw times fits]
  change (OriginalValidation.execute image.returns.validator built draft).bind
    (fun t => ReportReturn.resumeReport ReportReturn.expected.unary fields t times.validate) =
      some (.internal word message)
  change OriginalValidation.execute image.returns.validator built draft = some trace at replayed
  rw [replayed,Option.bind_some,← same,returned]

open RelationEvidence
open HeaderRoute (Launch)
open MeteredRoute (Price)
open BudgetedHeaders (Limit)
open MatchRelG3CliEndpoint (Format)

theorem accepted {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    {I S σ : Type} [BEq σ] [LawfulBEq σ]
    (program : VerifiedRoute.Program pg)
    (image : Image pin.mir pg.guarded.image.cli) (digest : KeyRoute.Feed → σ)
    {target : String} {early : Bool} {limit : Limit} {limits : Schema.Limits}
    {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
    {fmt : Format I S} {raw : List ClockSites.Reading} {file : ByteArray}
    {claim : Delivery.Seen} {ans : PairedReceipt.Pair}
    (ok : VerifiedRoute.check program target early limit limits svc argv fs fmt raw file claim = some ans)
    (header : ByteArray) :
    ∃ (l : Launch) (p : Price) (r : Observed.Run p.graphs),
      ReportLanguages.Returned program limits ans l p r ∧
      let pk := ReceiptDetail.packet pin (PinTransport.extend limits) l p r
      let x := l.route.val.fields.request
      let cfg := l.route.val.cfg.settings
      let fields := ReportReturn.measuredFields x cfg p.graphs pk.result.reply pk.clock.phases
      measured image false header argv x cfg p.graphs r.timed =
        some (.direct (.ok (pk.result.reply,fields))) ∧
      measured image true header argv x cfg p.graphs r.timed =
        some (.publish pk.result.reply fields 99) := by
  obtain ⟨l,p,r,returned,both⟩ := ReportReturn.accepted program image.returns digest ok
  refine ⟨l,p,r,returned,?_⟩
  dsimp only at both ⊢
  simpa only [measured, ReceiverSelection.at_report, both, Bind.bind, Option.bind_some] using accepted_report_owner image header argv _ _

end RegexRel.SourceRelation.Checked.ReportContinuation
