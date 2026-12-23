module

public import RegexRel.SourceRelation.Checked.AnalysisFormatBytes
public import RegexRel.SourceRelation.Checked.CliFix04
public import RegexRel.SourceRelation.Checked.ReportContinuation

/-! The reached validators compute the arguments of Internal from the
original operand matches. The formatted string and the CLI's nested
diagnostics are evaluated from their captured argument byte arrays. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.AnalysisValidatorFormat

open SourceMatch
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)
open RustSearchMachine (ProductQuery Query Profile)
open MatchJSON (Phases Settings)
open WitnessReplay (Trace Sites)

structure Code where
  unary : List String
  binary : List String
  debugField : Nat
  leftField : Nat
  rightField : Nat
  deriving DecidableEq, Repr

def expected : Code :=
  ⟨["witness "," did not replay in the language"],
    ["witness "," replayed as left=",", right=",""],0,1,2⟩

def read (mir : String) : Option Code := do
  let rows := (Artifact.rows mir).toArray
  let [debug,left,right] ← CallRoute.lines rows [
    (16590,"    bb10: {"),
    (16591,"        _22 = &((*_5).0: std::string::String);"),
    (16592,"        _23 = &_10;"),
    (16593,"        _24 = &_13;"),
    (16594,"        _21 = (move _22, move _23, move _24);"),
    (16595,"        _40 = no_retag copy (_21.§: &std::string::String);"),
    (16596,"        _26 = core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>(copy _40) -> [return: bb11, unwind unreachable];"),
    (16599,"    bb11: {"),
    (16600,"        _41 = no_retag copy (_21.§: &bool);"),
    (16601,"        _27 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _41) -> [return: bb12, unwind unreachable];"),
    (16604,"    bb12: {"),
    (16605,"        _42 = no_retag copy (_21.§: &bool);"),
    (16606,"        _28 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _42) -> [return: bb13, unwind unreachable];"),
    (16609,"    bb13: {"),
    (16610,"        _25 = [move _26, move _27, move _28];"),
    (16612,"        _30 = &_25;"),
    (16613,"        _20 = Arguments::<'_>::new::<41, 3>(move _29, copy _30) -> [return: bb14, unwind unreachable];"),
    (16617,"        _19 = format(move _20) -> [return: bb15, unwind unreachable];"),
    (16621,"        _18 = must_use::<std::string::String>(move _19) -> [return: bb16, unwind unreachable];"),
    (16625,"        _17 = AnalyzeError::Internal(move _18);"),
    (16626,"        _0 = Result::<(), AnalyzeError>::Err(move _17);"),
    (16627,"        goto -> bb23;"),
    (16758,"    bb8: {"),
    (16759,"        _16 = &((*_3).0: std::string::String);"),
    (16760,"        _15 = (move _16,);"),
    (16761,"        _29 = no_retag copy (_15.0: &std::string::String);"),
    (16762,"        _18 = core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>(copy _29) -> [return: bb9, unwind unreachable];"),
    (16765,"    bb9: {"),
    (16766,"        _17 = [move _18];"),
    (16768,"        _20 = &_17;"),
    (16769,"        _14 = Arguments::<'_>::new::<43, 1>(move _19, copy _20) -> [return: bb10, unwind unreachable];"),
    (16773,"        _13 = format(move _14) -> [return: bb11, unwind unreachable];"),
    (16777,"        _12 = must_use::<std::string::String>(move _13) -> [return: bb12, unwind unreachable];"),
    (16781,"        _11 = AnalyzeError::Internal(move _12);"),
    (16782,"        _0 = Result::<(), AnalyzeError>::Err(move _11);"),
    (16783,"        goto -> bb18;")] | none
  return ⟨← AnalysisFormatBytes.read rows 16767 19 43 1,
    ← AnalysisFormatBytes.read rows 16611 29 41 3,debug,left,right⟩

def debug := MatchRelG3Diagnostic.debugString

def Code.singleMessage (code : Code) (text : String) : Option String :=
  AnalysisFormatBytes.render code.unary [debug text]

def Code.pairMessage (code : Code) (text : String) (left right : Bool) : Option String := do
  let args := [Sum.inl text,Sum.inr left,Sum.inr right]
  let .inl word ← args[code.debugField]? | none
  let .inr first ← args[code.leftField]? | none
  let .inr second ← args[code.rightField]? | none
  AnalysisFormatBytes.render code.binary [debug word,toString first,toString second]

def Code.unaryRun (code : Code) (sites : Sites) (member : String → Option Bool)
    (report : BackendReport) : Option Trace := do
  let entry := sites.unaryWitness.destination (Product.boolTag report.witness.isSome)
  if entry = 3 then return WitnessReplay.bypass report 18
  guard (entry = 2)
  let text ← report.witness
  let bit ← member text
  match sites.unaryAccept.destination (Product.boolTag bit) with
  | 7 =>
    guard (sites.unaryWrite = 14)
    return WitnessReplay.unaryExit report text bit true
  | 8 =>
    let message ← code.singleMessage text
    return WitnessReplay.internal text message [0,1,2,4,5,6,8,9,10,11,12,18] [(.single,bit)]
  | _ => none

def Code.binaryRun (code : Code) (sites : Sites) (classifier : Product.Classifier)
    (kind : ProductQuery) (member : Product.Operand → String → Option Bool)
    (report : BackendReport) : Option Trace := do
  let entry := sites.pairWitness.destination (Product.boolTag report.witness.isSome)
  if entry = 3 then return WitnessReplay.bypass report 23
  guard (entry = 2)
  let text ← report.witness
  let a ← member sites.firstGraph text
  let b ← member sites.secondGraph text
  let tag ← Product.classify classifier kind (sites.firstBit.select a b) (sites.secondBit.select a b)
  match sites.pairAccept.destination (Product.boolTag tag.isSome) with
  | 17 =>
    guard (sites.pairWrite = 19)
    let actual ← tag
    return WitnessReplay.pairExit report text sites.firstGraph sites.secondGraph a b (some actual)
  | 10 =>
    let message ← code.pairMessage text a b
    return WitnessReplay.internal text message [0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,23]
      [(WitnessReplay.origin sites.firstGraph,a),(WitnessReplay.origin sites.secondGraph,b)]
  | _ => none

theorem unary_run_exact (sites : Sites) (member : String → Option Bool) (report : BackendReport) :
    expected.unaryRun sites member report = WitnessReplay.unary sites member report := by
  simp only [Code.unaryRun,WitnessReplay.unary]
  split
  · rfl
  simp only [Bind.bind]
  congr

theorem binary_run_exact (sites : Sites) (classifier : Product.Classifier)
    (kind : ProductQuery) (member : Product.Operand → String → Option Bool) (report : BackendReport) :
    expected.binaryRun sites classifier kind member report = WitnessReplay.binary sites classifier kind member report := by
  simp only [Code.binaryRun,WitnessReplay.binary]
  split
  · rfl
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext tag
  generalize sites.pairAccept.destination (Product.boolTag tag.isSome) = pc
  split <;> simp_all [Code.pairMessage, expected, AnalysisFormatBytes.render, WitnessReplay.pairExit,
    String.append_assoc, debug]

structure CliFormats where
  errorMessage : List String
  debugArg : List String
  stderr : List String
  deriving DecidableEq, Repr

def cliExpected : CliFormats :=
  ⟨["internal error: ","\nreproduce locally with: ","\nno data was uploaded"],["",""],["","\n"]⟩

def readCli (cli : String) : Option CliFormats := do
  let rows := (Artifact.rows cli).toArray
  return ⟨← AnalysisFormatBytes.read rows 19425 54 68 2,
    ← AnalysisFormatBytes.read rows 19510 9 2 1,
    ← AnalysisFormatBytes.read rows 16564 35 4 1 <|> (do
      guard ((CliFix04.checkedCode rows.toList 25815).isSome)
      AnalysisFormatBytes.read rows 26002 37 4 1)⟩

structure Image (mir cli : String) where
  caller : ReportContinuation.Image mir cli
  validator : Code
  validatorRead : read mir = some validator
  validatorExact : validator = expected
  formats : CliFormats
  formatsRead : readCli cli = some formats
  formatsExact : formats = cliExpected

def decode (mir cli : String) : Option (Image mir cli) := do
  match v : read mir, f : readCli cli with
  | some code,some formats =>
    if h : code = expected ∧ formats = cliExpected then
      let caller ← ReportContinuation.decode mir cli
      return ⟨caller,code,v,h.1,formats,f,h.2⟩
    else none
  | _,_ => none

variable {mir cli : String}

def simulate (image : Image mir cli) (sites : Sites) :
    (q : Query) → Profile q → BackendReport → Option Trace
  | .single g, side, report =>
    image.validator.unaryRun sites (OriginalValidation.member image.caller.returns.validator g side) report
  | .product kind l r, (left,right), report =>
    let checked := image.caller.returns.validator
    image.validator.binaryRun sites checked.sites.product.classifier kind
      (fun arg => match arg with
        | .left => OriginalValidation.member checked l left
        | .right => OriginalValidation.member checked r right) report

def validate (image : Image mir cli) (built : Prepared) (report : BackendReport) :
    Option Trace :=
  simulate image image.caller.returns.validator.sites.sites built.query built.profile report

theorem validate_exact (image : Image mir cli) (built : Prepared) (report : BackendReport) :
    validate image built report = OriginalValidation.execute image.caller.returns.validator built report := by
  rcases built with ⟨q,profile⟩
  simp only [validate,OriginalValidation.execute]
  cases q with
  | single => simp only [simulate,OriginalValidation.simulate,image.validatorExact,unary_run_exact]
  | product =>
    cases profile
    simp only [simulate,OriginalValidation.simulate,image.validatorExact,binary_run_exact]
    rfl

/-- The only failed unary comparison comes from the checked original graph.
The diagnostic includes the exact rejected word and has no report writes. -/
theorem unary_rejected (image : Image mir cli) (g : RustNfaArena.Nfa)
    (side : RustSearchMachine.Side g) (raw : BackendReport) (word : String)
    (present : raw.witness = some word)
    (falseBit : OriginalValidation.member image.caller.returns.validator g side word = some false) :
    ∃ trace, validate image ⟨.single g,side⟩ raw = some trace ∧
      trace.calls = [(.single,false)] ∧ trace.result = .error word ∧
      trace.diagnostic = AnalysisFormatBytes.render expected.unary [debug word] ∧
      trace.dropped = false ∧ trace.refreshed = false := by
  obtain ⟨bit, read, run⟩ := OriginalValidation.unary_calls image.caller.returns.validator g side raw word present
  rw [falseBit] at read
  have same := Option.some.inj read
  subst bit
  rw [validate_exact,run]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A rejected pair renders the two measured membership bits in original
operand order. The classification chooses the error arm independently of
the worker's provisional relation tag. -/
theorem binary_rejected (image : Image mir cli) (kind : ProductQuery) (l r : RustNfaArena.Nfa)
    (left : RustSearchMachine.Side l) (right : RustSearchMachine.Side r)
    (raw : BackendReport) (word : String) (a b : Bool) (present : raw.witness = some word)
    (leftBit : OriginalValidation.member image.caller.returns.validator l left word = some a)
    (rightBit : OriginalValidation.member image.caller.returns.validator r right word = some b)
    (rejected : RustNfaBackend.binaryTag kind a b = none) :
    ∃ trace, validate image ⟨.product kind l r,(left,right)⟩ raw = some trace ∧
      trace.calls = [(.left,a),(.right,b)] ∧ trace.result = .error word ∧
      trace.diagnostic = AnalysisFormatBytes.render expected.binary [debug word,toString a,toString b] ∧
      trace.dropped = false ∧ trace.refreshed = false := by
  obtain ⟨first,last,la,rb,run⟩ :=
    OriginalValidation.pair_calls image.caller.returns.validator kind l r left right raw word present
  rw [leftBit] at la
  rw [rightBit] at rb
  have sameFirst := Option.some.inj la
  have sameLast := Option.some.inj rb
  subst first
  subst last
  rw [validate_exact,run,rejected]
  refine ⟨_,rfl,rfl,rfl,?_,rfl,rfl⟩
  simp [WitnessReplay.pairExit,WitnessReplay.internal,expected,AnalysisFormatBytes.render,debug,String.append_assoc]

def returned (image : Image mir cli) (viaCLI : Bool) (x : Request) (cfg : Settings)
    (built : Prepared) (raw : BackendReport) (times : Phases) : Option ReportReturn.Returned := do
  let p := image.caller.returns
  let fields ← OutcomeReport.report p.outcome viaCLI x cfg built raw times
  let trace ← validate image built {raw with witness := fields.witness.map (·.value)}
  let calls := p.outcome.dispatch.receiver.calls
  let _ ← CallRoute.validatorSlots calls x
  let result ← CallRoute.unwind calls x trace.result
  let _ ← if viaCLI then CallRoute.resume calls result else some result
  ReportReturn.resumeReport (p.code.forRequest x) fields trace times.validate

theorem returned_exact (image : Image mir cli) (viaCLI : Bool) (x : Request) (cfg : Settings)
    (built : Prepared) (raw : BackendReport) (times : Phases) :
    returned image viaCLI x cfg built raw times = ReportReturn.run image.caller.returns viaCLI x cfg built raw times := by
  simp only [returned,ReportReturn.run,validate_exact]

def CliFormats.argument (formats : CliFormats) (arg : String) : Option String :=
  AnalysisFormatBytes.render formats.debugArg [debug arg]

theorem cli_arguments_exact (args : List String) :
    args.mapM cliExpected.argument = some (MatchRelG3Diagnostic.debugArgs args) := by
  induction args with
  | nil => rfl
  | cons arg args ih =>
    rw [List.mapM_cons]
    have one : cliExpected.argument arg = some (debug arg) := by
      change some ("" ++ debug arg ++ "") = _
      simp
    simp only [one,Bind.bind,Option.bind_some,ih,MatchRelG3Diagnostic.debugArgs,List.map_cons,debug]
    rfl

def CliFormats.diagnostic (formats : CliFormats) (code : ReportContinuation.ErrorCode)
    (args : List String) (msg : String) : Option (UInt8 × String) := do
  guard (code.internal == 2 && code.errorField == 0)
  let quoted ← args.mapM formats.argument
  let fields := [msg,String.intercalate " " quoted]
  let first ← fields[code.firstArgument]?
  let second ← fields[code.secondArgument]?
  guard (CallRoute.release [41,38,37] [28,34,35] code.cleanup)
  let text ← AnalysisFormatBytes.render formats.errorMessage [first,second]
  return (code.exit,text)

def CliFormats.main (formats : CliFormats) (code : ReportContinuation.MainCode)
    (header : ByteArray) (err : UInt8 × String) : Option Delivery.Seen := do
  guard (code.codeField == 0 && code.messageField == 1)
  guard ((code.error == 17 && CallRoute.release [28,3,1] [23,24,25] code.cleanup) ||
    (code.error == 20 && CallRoute.release [30,1] [26,27] code.cleanup))
  let text ← AnalysisFormatBytes.render formats.stderr [err.2]
  return ⟨.exit err.1,header,text.toUTF8⟩

def handoff (image : Image mir cli) (viaCLI : Bool) (header : ByteArray) (args : List String) :
    ReportReturn.Returned → Option ReportContinuation.Exit
  | .internal _ msg =>
    if !viaCLI then some (.direct (.error msg)) else do
      let code := image.caller.code
      guard (code.route.error == 87 && (code.route.residual == 136 || code.route.residual == 134))
      let err ← image.formats.diagnostic code.diagnostic args msg
      guard (CallRoute.release [94,1] [137,138] code.route.cleanup ||
        CallRoute.release [94,1] [135,136] code.route.cleanup)
      return .terminate (← image.formats.main code.main header err)
  | .report reply fields => ReportContinuation.handoff image.caller.code viaCLI header args (.report reply fields)

theorem handoff_exact (image : Image mir cli) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (answer : ReportReturn.Returned) :
    handoff image viaCLI header args answer = ReportContinuation.handoff image.caller.code viaCLI header args answer := by
  cases answer with
  | report => rfl
  | internal word msg =>
    cases viaCLI
    · rfl
    · rcases image.caller.exactCode with same | same <;>
        simp [handoff,ReportContinuation.handoff,same,image.formatsExact,
          CliFormats.diagnostic,ReportContinuation.renderInternal,
          CliFormats.main,ReportContinuation.mainError,ReportContinuation.canonical,
          ReportContinuation.canonical04,CallRoute.release] <;>
        rw [cli_arguments_exact] <;>
        simp [cliExpected,AnalysisFormatBytes.render,String.append_assoc,ByteArray.append_assoc]

def run (image : Image mir cli) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (x : Request) (cfg : Settings) (built : Prepared) (raw : BackendReport) (times : Phases) :
    Option ReportContinuation.Exit := do
  let _ ← ReceiverSelection.atReport image.caller.accessor viaCLI x
  let answer ← returned image viaCLI x cfg built raw times
  handoff image viaCLI header args answer

theorem run_exact (image : Image mir cli) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (x : Request) (cfg : Settings) (built : Prepared) (raw : BackendReport) (times : Phases) :
    run image viaCLI header args x cfg built raw times =
      ReportContinuation.run image.caller viaCLI header args x cfg built raw times := by
  simp only [run,ReportContinuation.run,returned_exact,handoff_exact]

/-- The CLI and library errors are computed using the same rejected word
and the same original operands. Successful reports and no-witness
bypasses use the inherited continuation. -/
theorem rejects (image : Image mir cli) (header : ByteArray) (args : List String)
    (x : Request) (cfg : Settings) (built : Prepared) (raw : BackendReport) (times : Phases)
    {res : RustNfaArena.Resources} {input : RegexScalarCodec.QueryInput} {word : String} {trace : Trace}
    (prepared : RegexAbsenceCertificate.prepare res input = some built)
    (fits : AuxRoute.baseTotal times < 2^128)
    (present : (OutcomeReport.model x cfg built raw times).witness.map (·.value) = some word)
    (replayed : validate image built
      {raw with witness := (OutcomeReport.model x cfg built raw times).witness.map (·.value)} = some trace)
    (invalid : RustSearchWitness.decode word ∉ RegexAbsenceCertificate.counterexampleLanguage input) :
    ∃ msg, trace.diagnostic = some msg ∧
      run image false header args x cfg built raw times = some (.direct (.error msg)) ∧
      run image true header args x cfg built raw times =
        some (.terminate ⟨.exit 3,header,ReportContinuation.stderr args msg⟩) := by
  rw [validate_exact] at replayed
  simp only [run_exact]
  exact ReportContinuation.rejected_witness image.caller header args x cfg built raw times
    prepared fits present replayed invalid

def measured (image : Image mir cli) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (x : Request) (cfg : Settings) (built : Prepared) (timed : Clock.Result built.query) :
    Option ReportContinuation.Exit :=
  run image viaCLI header args x cfg built (RustNfaBackend.project built.profile timed.worker)
    timed.trace.phases

theorem measured_exact (image : Image mir cli) (viaCLI : Bool) (header : ByteArray)
    (args : List String) (x : Request) (cfg : Settings) (built : Prepared)
    (timed : Clock.Result built.query) :
    measured image viaCLI header args x cfg built timed =
      ReportContinuation.measured image.caller viaCLI header args x cfg built timed := by
  rw [measured,run_exact]
  rfl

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
  simpa only [measured_exact] using ReportContinuation.accepted program image.caller digest ok header

end RegexRel.SourceRelation.Checked.AnalysisValidatorFormat
