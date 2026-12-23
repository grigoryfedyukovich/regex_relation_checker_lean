module

public import RegexRel.SourceRelation.Checked.DispatchRoute

/-! A parser's unsupported result has its own report continuation.
The selected trait calls are made on the original caller's object
before any graph exists. A syntax failure uses the separate
AnalyzeError continuation. A rejected draft uses the post-search
continuation and retains its rejected witness. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.FailureDispatch

open SourceMatch
open MatchRelA4Unsupported (FrontendError)
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)
open DispatchRoute (MetadataCall MetadataCode MetadataMethod MetadataValue Tables)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Caller where
  receiver : Nat
  label : String
  deriving DecidableEq

structure ReportArguments where
  name : Nat
  version : Nat
  orientation : Nat
  order : Nat
  deriving DecidableEq

structure Code where
  left : Caller
  right : Caller
  unary : Caller
  arguments : ReportArguments
  diagnostic : String
  deriving DecidableEq

def Code.caller (code : Code) : Side → Caller
  | .regex => code.unary
  | .left => code.left
  | .right => code.right

def expected : Code :=
  ⟨⟨5,"left"⟩,⟨5,"right"⟩,⟨3,"regex"⟩,⟨6,6,6,6⟩,"RR_UNSUPPORTED"⟩

def literal (rows : Array String) (line slot : Nat) : Option String := do
  AuxRoute.between (← rows[line - 1]?) s!"        _{slot} = const \"" "\";"

def readCode (rows : Array String) : Option Code := do
  let _ ← CallRoute.lines rows [
    (74106, r###"        switchInt(move _25) -> [0: bb17, otherwise: bb16];"###),
    (74118, r###"        _33 = <FrontendError as Into<AnalyzeError>>::into(copy _32) -> [return: bb20, unwind unreachable];"###),
    (74126, r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _28);"###),
    (74127, r###"        goto -> bb61;"###),
    (74131, r###"        _0 = Result::<report::Report, AnalyzeError>::Err(move _33);"###),
    (74132, r###"        goto -> bb61;"###),
    (74155, r###"        switchInt(move _40) -> [0: bb26, otherwise: bb25];"###),
    (74167, r###"        _48 = <FrontendError as Into<AnalyzeError>>::into(copy _47) -> [return: bb29, unwind unreachable];"###),
    (74175, r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _43);"###),
    (74176, r###"        goto -> bb60;"###),
    (74180, r###"        _0 = Result::<report::Report, AnalyzeError>::Err(move _48);"###),
    (74181, r###"        goto -> bb60;"###),
    (74527, r###"        switchInt(move _11) -> [0: bb8, otherwise: bb7];"###),
    (74532, r###"        _15 = Query::Empty;"###),
    (74540, r###"        _20 = <FrontendError as Into<AnalyzeError>>::into(copy _19) -> [return: bb11, unwind unreachable];"###),
    (74548, r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _14);"###),
    (74549, r###"        goto -> bb34;"###),
    (74553, r###"        _0 = Result::<report::Report, AnalyzeError>::Err(move _20);"###),
    (74554, r###"        goto -> bb34;"###),
    (16017, r###"fn unsupported_report(_1: Query, _2: &str, _3: FrontendError, _4: &Config, _5: Duration, _6: &dyn RelationBackend) -> report::Report {"###),
    (16061, r###"    bb0: {"###),
    (16063, r###"    }"###),
    (16064, r###""###),
    (16065, r###"    bb1: {"###),
    (16066, r###"        _8 = <str as ToOwned>::to_owned(copy _9) -> [return: bb2, unwind unreachable];"###),
    (16067, r###"    }"###),
    (16068, r###""###),
    (16069, r###"    bb2: {"###),
    (16071, r###"    }"###),
    (16072, r###""###),
    (16073, r###"    bb3: {"###),
    (16074, r###"        _10 = <str as ToOwned>::to_owned(copy _11) -> [return: bb4, unwind unreachable];"###),
    (16075, r###"    }"###),
    (16076, r###""###),
    (16077, r###"    bb4: {"###),
    (16079, r###"    }"###),
    (16080, r###""###),
    (16081, r###"    bb5: {"###),
    (16082, r###"        _12 = <str as ToOwned>::to_owned(copy _13) -> [return: bb6, unwind unreachable];"###),
    (16083, r###"    }"###),
    (16084, r###""###),
    (16085, r###"    bb6: {"###),
    (16086, r###"        _14 = std::option::Option::<OrientationSelection>::None;"###),
    (16087, r###"        _7 = BackendInfo { name: move _8, version: move _10, orientation: move _12, orientation_selection: move _14 };"###),
    (16088, r###"        _15 = Verdict::Unsupported;"###),
    (16089, r###"        _16 = std::option::Option::<Witness>::None;"###),
    (16091, r###"        _18 = <str as ToOwned>::to_owned(move _19) -> [return: bb7, unwind unreachable];"###),
    (16092, r###"    }"###),
    (16093, r###""###),
    (16094, r###"    bb7: {"###),
    (16095, r###"        _21 = &(_3.1: std::string::String);"###),
    (16096, r###"        _20 = <std::string::String as Clone>::clone(move _21) -> [return: bb8, unwind unreachable];"###),
    (16097, r###"    }"###),
    (16098, r###""###),
    (16099, r###"    bb8: {"###),
    (16100, r###"        _23 = <str as ToOwned>::to_owned(copy _2) -> [return: bb9, unwind unreachable];"###),
    (16101, r###"    }"###),
    (16102, r###""###),
    (16103, r###"    bb9: {"###),
    (16104, r###"        _22 = std::option::Option::<std::string::String>::Some(move _23);"###),
    (16105, r###"        _24 = std::option::Option::<FrontendError>::Some(copy _3);"###),
    (16106, r###"        _25 = assumptions(copy _4) -> [return: bb10, unwind unreachable];"###),
    (16107, r###"    }"###),
    (16108, r###""###),
    (16109, r###"    bb10: {"###),
    (16110, r###"        _17 = Diagnostic { id: move _18, message: move _20, input: move _22, error: move _24, assumptions: move _25 };"###),
    (16111, r###"        _27 = std::option::Option::<usize>::None;"###),
    (16112, r###"        _28 = copy ((*_4).1: usize);"###),
    (16113, r###"        _29 = copy ((*_4).2: u64);"###),
    (16114, r###"        _30 = copy ((*_4).0: config::Alphabet);"###),
    (16115, r###"        _34 = &_5;"###),
    (16116, r###"        _33 = Duration::as_millis(move _34) -> [return: bb11, unwind unreachable];"###),
    (16117, r###"    }"###),
    (16118, r###""###),
    (16119, r###"    bb11: {"###),
    (16120, r###"        _35 = <Timings as Default>::default() -> [return: bb12, unwind unreachable];"###),
    (16121, r###"    }"###),
    (16122, r###""###),
    (16123, r###"    bb12: {"###),
    (16124, r###"        _32 = Timings { parsing_ms: move _33, automata_build_ms: copy (_35.1: u128), backend_ms: copy (_35.2: u128), witness_extraction_ms: copy (_35.3: u128), witness_validation_ms: copy (_35.4: u128), rendering_ms: copy (_35.5: u128), total_ms: copy (_35.6: u128) };"###),
    (16125, r###"        _37 = &mut _32;"###),
    (16126, r###"        _36 = Timings::refresh_total(move _37) -> [return: bb13, unwind unreachable];"###),
    (16127, r###"    }"###),
    (16128, r###""###),
    (16129, r###"    bb13: {"###),
    (16130, r###"        _31 = move _32;"###),
    (16131, r###"        _26 = Statistics { left_nfa_states: const 0_usize, right_nfa_states: move _27, visited_product_states: const 0_usize, generated_transitions: const 0_usize, max_product_states: move _28, timeout_ms: move _29, alphabet: move _30, timings: move _31 };"###),
    (16133, r###"    }"###),
    (16134, r###""###),
    (16135, r###"    bb14: {"###),
    (16136, r###"        _0 = report::Report { schema_version: const "1", tool_version: const "0.1.2", backend: move _7, query: copy _1, verdict: move _15, witness: move _16, diagnostic: move _17, statistics: move _26, semantics: move _38 };"###),
    (16137, r###"        return;"###)]
  let [left, right, one, n, v, o, w] ← CallRoute.lines rows [
    (74122, r###"        _28 = unsupported_report(copy _1, move _29, copy _23, copy _4, move _30, copy _§) -> [return: bb19, unwind unreachable];"###),
    (74171, r###"        _43 = unsupported_report(copy _1, move _44, copy _38, copy _4, move _45, copy _§) -> [return: bb28, unwind unreachable];"###),
    (74544, r###"        _14 = unsupported_report(move _15, move _16, copy _9, copy _2, move _17, copy _§) -> [return: bb10, unwind unreachable];"###),
    (16062, r###"        _9 = <dyn RelationBackend as RelationBackend>::name(copy _§) -> [return: bb1, unwind unreachable];"###),
    (16070, r###"        _11 = <dyn RelationBackend as RelationBackend>::version(copy _§) -> [return: bb3, unwind unreachable];"###),
    (16078, r###"        _13 = <dyn RelationBackend as RelationBackend>::orientation(copy _§) -> [return: bb5, unwind unreachable];"###),
    (16132, r###"        _38 = semantics(copy _4, copy _§) -> [return: bb14, unwind unreachable];"###)] | none
  let l ← literal rows 74111 29
  let r ← literal rows 74160 44
  let u ← literal rows 74533 16
  let id ← literal rows 16090 19
  return ⟨⟨left,l⟩,⟨right,r⟩,⟨one,u⟩,⟨n,v,o,w⟩,id⟩

structure Image (mir cli : String) where
  dispatch : DispatchRoute.Image mir cli
  code : Code
  bound : readCode (Artifact.rows mir).toArray = some code
  exactCode : code = expected

def decode (mir cli : String) : Option (Image mir cli) := do
  let dispatch ← DispatchRoute.decode mir cli
  match h : readCode (Artifact.rows mir).toArray with
  | none => none
  | some code =>
    if eq : code = expected then some ⟨dispatch,code,h,eq⟩ else none

structure UnsupportedReport where
  backend : AuxRoute.BackendCode
  diagnostic : String
  input : String
  error : FrontendError
  calls : List MetadataCall

def callerSlot : Side → Nat
  | .regex => 3
  | .left | .right => 5

def Code.report (code : Code) (metadata : MetadataCode) (tables : Tables)
    (receiver : ReceiverRoute.Receiver) (side : Side) (error : FrontendError) :
    Option UnsupportedReport := do
  let caller := code.caller side
  let callerFrame : ReceiverRoute.Frame := [(callerSlot side,.erased receiver)]
  let .erased object ← callerFrame.read caller.receiver | none
  let calleeFrame : ReceiverRoute.Frame := [(6,.erased object)]
  let call := fun slot method => do
    let .erased self ← calleeFrame.read slot | none
    metadata.call tables self method
  let (.text name, ns) ← call code.arguments.name .name | none
  let (.text version, vs) ← call code.arguments.version .version | none
  let (.text orientation, os) ← call code.arguments.orientation .orientation | none
  let (.text order, ws) ← call code.arguments.order .witnessOrder | none
  return ⟨⟨name,version,orientation,order⟩,code.diagnostic,caller.label,error,ns ++ vs ++ os ++ ws⟩

variable {mir cli : String}

def receiver (p : DispatchRoute.Image mir cli) (viaCLI : Bool) (x : Request) :
    Option ReceiverRoute.Receiver :=
  if viaCLI then ReceiverRoute.cliReceiver p.receiver .automata .forward x
  else ReceiverRoute.directReceiver p.receiver x

theorem receiver_exact (p : DispatchRoute.Image mir cli) (viaCLI : Bool) (x : Request) :
    receiver p viaCLI x = some (ReceiverRoute.expectedTrace viaCLI x).entry := by
  cases viaCLI
  · exact ReceiverRoute.direct_receiver_exact p.receiverBound x
  · exact ReceiverRoute.cli_receiver_exact p.receiverBound .automata .forward x

def unsupported (p : Image mir cli) (viaCLI : Bool) (x : Request) (side : Side)
    (error : FrontendError) : Option UnsupportedReport := do
  let object ← receiver p.dispatch viaCLI x
  p.code.report p.dispatch.metadata p.dispatch.tables object side error

def expectedUnsupported (viaCLI : Bool) (x : Request) (side : Side) (error : FrontendError) :
    UnsupportedReport :=
  let calls := (DispatchRoute.expectedMetadataCalls viaCLI x).filter
    (fun call => call.method != .selection)
  ⟨AuxRoute.expectedBackend, "RR_UNSUPPORTED", (expected.caller side).label, error, calls⟩

theorem unsupported_exact (p : Image mir cli) (viaCLI : Bool) (x : Request) (side : Side)
    (error : FrontendError) :
    unsupported p viaCLI x side error = some (expectedUnsupported viaCLI x side error) := by
  simp only [unsupported,receiver_exact,Bind.bind,Option.bind_some,p.exactCode,
    p.dispatch.tablesExact,p.dispatch.metadataExact]
  cases viaCLI <;> cases x <;> cases side <;> rfl

inductive Trace where
  | regular (dispatch : ReceiverRoute.Trace) (metadata : DispatchRoute.MetadataTrace)
  | earlyReport (report : UnsupportedReport)
  | syntax
  | rejectedDraft (dispatch : ReceiverRoute.Trace) (metadata : DispatchRoute.MetadataTrace)

structure Result where
  analysis : AnalysisReturn
  trace : Trace

variable {ctx : Canonical.Context} {pg : CommandTrace.Program ctx.pin}

def explain (p : Image mir cli) (viaCLI : Bool) (x : Request) :
    AnalysisReturn → Option Trace
  | .frontend (.unsupported side error) => (unsupported p viaCLI x side error).map .earlyReport
  | .frontend (.input ..) => some .syntax
  | .success _ => (DispatchRoute.resolve p.dispatch viaCLI canonical x).map fun t => .regular t.1 t.2
  | .invalidWitness _ =>
    (DispatchRoute.resolve p.dispatch viaCLI canonical x).map fun t => .rejectedDraft t.1 t.2

def expectedTrace (viaCLI : Bool) (x : Request) : AnalysisReturn → Trace
  | .frontend (.unsupported side error) => .earlyReport (expectedUnsupported viaCLI x side error)
  | .frontend (.input ..) => .syntax
  | .success _ => .regular (ReceiverRoute.expectedTrace viaCLI x)
      ⟨AuxRoute.expectedBackend, none, DispatchRoute.expectedMetadataCalls viaCLI x⟩
  | .invalidWitness _ => .rejectedDraft (ReceiverRoute.expectedTrace viaCLI x)
      ⟨AuxRoute.expectedBackend, none, DispatchRoute.expectedMetadataCalls viaCLI x⟩

theorem explain_exact (p : Image mir cli) (viaCLI : Bool) (x : Request) (answer : AnalysisReturn) :
    explain p viaCLI x answer = some (expectedTrace viaCLI x answer) := by
  cases answer with
  | frontend e => cases e <;> simp [explain,expectedTrace,unsupported_exact]
  | success _ | invalidWitness _ => simp [explain,expectedTrace,DispatchRoute.resolve_exact]

/-- Attach the continuation of the specific return from the checked
analysis. In particular, frontend rejection reaches no search method. -/
def run (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : Image ctx.pin.mir pg.cli) (validator : OriginalValidation.Image ctx.pin.mir)
    (viaCLI : Bool) (x : Request) : Option Result := do
  let answer ← DispatchRoute.run ctx pg p.dispatch validator viaCLI x
  let trace ← explain p viaCLI x answer
  return ⟨answer,trace⟩

theorem run_exact (p : Image ctx.pin.mir pg.cli) (validator : OriginalValidation.Image ctx.pin.mir)
    (viaCLI : Bool) (x : Request) :
    run ctx pg p validator viaCLI x =
      (DispatchRoute.run ctx pg p.dispatch validator viaCLI x).map
        (fun answer => ⟨answer,expectedTrace viaCLI x answer⟩) := by
  simp only [run,explain_exact,Bind.bind,Option.bind_some]
  cases DispatchRoute.run ctx pg p.dispatch validator viaCLI x <;> rfl

/-- Execute the error continuation with a proposed draft. The selected
receiver and report metadata are those of the regular pre-validation
path. A rejected draft keeps its text through both callers. -/
def rejectDraft (p : Image mir cli) (validator : OriginalValidation.Image mir)
    (viaCLI : Bool) (x : Request) (built : Prepared) (draft : BackendReport) : Option Result := do
  let (dispatch,metadata) ← DispatchRoute.resolve p.dispatch viaCLI canonical x
  let .error bad ← OriginalValidation.validate validator built draft | none
  let result ← CallRoute.unwind p.dispatch.receiver.calls x (.error bad)
  let returned ← if viaCLI then CallRoute.resume p.dispatch.receiver.calls result else some result
  return ⟨returned,.rejectedDraft dispatch metadata⟩

theorem rejectDraft_exact (p : Image mir cli) (validator : OriginalValidation.Image mir)
    (viaCLI : Bool) (x : Request) (built : Prepared) (draft : BackendReport) {bad : String}
    (rejected : OriginalValidation.validate validator built draft = some (.error bad)) :
    rejectDraft p validator viaCLI x built draft =
      some ⟨.invalidWitness bad,expectedTrace viaCLI x (.invalidWitness bad)⟩ := by
  have decoded := ReceiverRoute.calls_bound p.dispatch.receiverBound
  simp only [rejectDraft, DispatchRoute.resolve_exact, rejected, Bind.bind, Option.bind_some,
    CallRoute.unwind_exact decoded, CallRoute.resume_exact decoded, expectedTrace]
  cases viaCLI <;> rfl

end RegexRel.SourceRelation.Checked.FailureDispatch
