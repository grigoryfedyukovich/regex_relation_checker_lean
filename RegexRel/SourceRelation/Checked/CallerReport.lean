module

public import RegexRel.SourceRelation.Checked.FailureDispatch
public import RegexRel.SourceRelation.Checked.FailureTrace

/-! Both relation callers reach the same unsupported report constructor.
This image uses the report machine for the selected body and obtains the
metadata from the actual caller receiver. It also executes the separate
From<FrontendError> body for syntax failures. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CallerReport

open SourceMatch
open RelationModel (Request)
open MatchJSON (Settings)
open MatchRelA4Unsupported (FrontendError)
open MatchRelA4BaseReport (Value Runtime Block Assignment Operand)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

structure Code where
  messageField : Nat
  diagnosticInput : Nat
  capField : Nat
  timeoutField : Nat
  alphabetField : Nat
  durationSource : Nat
  elapsedRegister : Nat
  leftStates : Nat
  visited : Nat
  generated : Nat
  querySource : Nat
  errorSource : Nat
  deriving DecidableEq, Repr

def expected : Code := ⟨1,2,1,2,0,5,33,0,0,0,1,1⟩

/-- Every reached constructor block is already represented by the shared
report machine. This table binds its steps and decodes projections that
can affect the resulting row even without changing the Rust-side types. -/
def readCode (rows : Array String) : Option Code := do
  let _ ← CallRoute.lines rows [
    (5910, r#"fn analysis::<impl at src/analysis.rs:56:13: 56:17>::from(_1: FrontendError) -> AnalyzeError {"#),
    (5914, r#"    bb0: {"#),
    (5916, r#"        return;"#),
    (16061, r#"    bb0: {"#),
    (16062, r#"        _9 = <dyn RelationBackend as RelationBackend>::name(copy _6) -> [return: bb1, unwind unreachable];"#),
    (16066, r#"        _8 = <str as ToOwned>::to_owned(copy _9) -> [return: bb2, unwind unreachable];"#),
    (16070, r#"        _11 = <dyn RelationBackend as RelationBackend>::version(copy _6) -> [return: bb3, unwind unreachable];"#),
    (16074, r#"        _10 = <str as ToOwned>::to_owned(copy _11) -> [return: bb4, unwind unreachable];"#),
    (16078, r#"        _13 = <dyn RelationBackend as RelationBackend>::orientation(copy _6) -> [return: bb5, unwind unreachable];"#),
    (16082, r#"        _12 = <str as ToOwned>::to_owned(copy _13) -> [return: bb6, unwind unreachable];"#),
    (16086, r#"        _14 = std::option::Option::<OrientationSelection>::None;"#),
    (16087, r#"        _7 = BackendInfo { name: move _8, version: move _10, orientation: move _12, orientation_selection: move _14 };"#),
    (16088, r#"        _15 = Verdict::Unsupported;"#),
    (16089, r#"        _16 = std::option::Option::<Witness>::None;"#),
    (16090, r#"        _19 = const "RR_UNSUPPORTED";"#),
    (16091, r#"        _18 = <str as ToOwned>::to_owned(move _19) -> [return: bb7, unwind unreachable];"#),
    (16096, r#"        _20 = <std::string::String as Clone>::clone(move _21) -> [return: bb8, unwind unreachable];"#),
    (16104, r#"        _22 = std::option::Option::<std::string::String>::Some(move _23);"#),
    (16105, r#"        _24 = std::option::Option::<FrontendError>::Some(copy _3);"#),
    (16106, r#"        _25 = assumptions(copy _4) -> [return: bb10, unwind unreachable];"#),
    (16110, r#"        _17 = Diagnostic { id: move _18, message: move _20, input: move _22, error: move _24, assumptions: move _25 };"#),
    (16111, r#"        _27 = std::option::Option::<usize>::None;"#),
    (16116, r#"        _33 = Duration::as_millis(move _34) -> [return: bb11, unwind unreachable];"#),
    (16120, r#"        _35 = <Timings as Default>::default() -> [return: bb12, unwind unreachable];"#),
    (16125, r#"        _37 = &mut _32;"#),
    (16126, r#"        _36 = Timings::refresh_total(move _37) -> [return: bb13, unwind unreachable];"#),
    (16130, r#"        _31 = move _32;"#),
    (16132, r#"        _38 = semantics(copy _4, copy _6) -> [return: bb14, unwind unreachable];"#),
    (16137, r#"        return;"#)]
  let [message, input, cap, timeout, alphabet, duration, elapsed, states, visits, moves, query, err] ←
    CallRoute.lines rows [
      (16095, r#"        _21 = &(_3.§: std::string::String);"#),
      (16100, r#"        _23 = <str as ToOwned>::to_owned(copy _§) -> [return: bb9, unwind unreachable];"#),
      (16112, r#"        _28 = copy ((*_4).§: usize);"#),
      (16113, r#"        _29 = copy ((*_4).§: u64);"#),
      (16114, r#"        _30 = copy ((*_4).§: config::Alphabet);"#),
      (16115, r#"        _34 = &_§;"#),
      (16124, r#"        _32 = Timings { parsing_ms: move _§, automata_build_ms: copy (_35.1: u128), backend_ms: copy (_35.2: u128), witness_extraction_ms: copy (_35.3: u128), witness_validation_ms: copy (_35.4: u128), rendering_ms: copy (_35.5: u128), total_ms: copy (_35.6: u128) };"#),
      (16131, r#"        _26 = Statistics { left_nfa_states: const §_usize, right_nfa_states: move _27, visited_product_states: const §_usize, generated_transitions: const §_usize, max_product_states: move _28, timeout_ms: move _29, alphabet: move _30, timings: move _31 };"#),
      (16136, r#"        _0 = report::Report { schema_version: const "1", tool_version: const "0.1.2", backend: move _7, query: copy _§, verdict: move _15, witness: move _16, diagnostic: move _17, statistics: move _26, semantics: move _38 };"#),
      (5915, r#"        _0 = AnalyzeError::Input(copy _§);"#)] | none
  return ⟨message,input,cap,timeout,alphabet,duration,elapsed,states,visits,moves,query,err⟩

def Code.body (c : Code) : List Block :=
  let source := MatchRelA4Unsupported.pinnedUnsupported
  let reg := Operand.reg
  let literal := fun n => Operand.literal (.number n)
  source
    |>.set 7 ⟨[.read 21 (.field 3 c.messageField)], .call 20 .own [reg 21] 8⟩
    |>.set 8 ⟨[], .call 23 .own [reg c.diagnosticInput] 9⟩
    |>.set 10 ⟨[
      .aggregate 17 [reg 18,reg 20,reg 22,reg 24,reg 25],
      .read 27 (.literal .absent), .read 28 (.field 4 c.capField),
      .read 29 (.field 4 c.timeoutField), .read 30 (.field 4 c.alphabetField),
      .borrow 34 c.durationSource], .call 33 .millis [reg 34] 11⟩
    |>.set 12 ⟨[
      .aggregate 32 [reg c.elapsedRegister,.field 35 1,.field 35 2,.field 35 3,
        .field 35 4,.field 35 5,.field 35 6], .borrow 37 32], .call 36 .refresh [reg 37] 13⟩
    |>.set 13 ⟨[.read 31 (reg 32), .aggregate 26 [literal c.leftStates,reg 27,literal c.visited,
      literal c.generated,reg 28,reg 29,reg 30,reg 31]], .call 38 .semantics [reg 4,reg 6] 14⟩
    |>.set 14 ⟨[.aggregate 0 [.literal (.text "1"), .literal (.text "0.1.2"),
      reg 7,reg c.querySource,reg 15,reg 16,reg 17,reg 26,reg 38]], .ret⟩

theorem expected_body : expected.body = MatchRelA4Unsupported.pinnedUnsupported := rfl

structure Image (mir cli : String) where
  dispatch : FailureDispatch.Image mir cli
  auxiliary : AuxRoute.Program
  auxiliaryBound : AuxRoute.decode mir = some auxiliary
  code : Code
  codeBound : readCode (Artifact.rows mir).toArray = some code
  codeExact : code = expected
  reportBodies : Diagnostics.check mir = true

def decode (mir cli : String) : Option (Image mir cli) := do
  let dispatch ← FailureDispatch.decode mir cli
  match aux : AuxRoute.decode mir with
  | none => none
  | some auxiliary =>
    match body : readCode (Artifact.rows mir).toArray with
    | none => none
    | some code =>
      if h : code = expected ∧ Diagnostics.check mir = true then
        some ⟨dispatch,auxiliary,aux,code,body,h.1,h.2⟩
      else none

variable {mir cli : String}

/-- The Rust function passes the original query through to the report.
The shared evaluator uses a query value supplied by its caller. -/
def queryRow (x : Request) : Value → Option Value
  | .row (schema :: tool :: metadata :: .query .match :: fields) =>
    some (.row (schema :: tool :: metadata :: .text (Rendering.name x) :: fields))
  | _ => none

def assemble (code : Code) (metadata : FailureDispatch.UnsupportedReport) (assumptions : List String)
    (cfg : Settings) (x : Request) (parsing : Nat) : Option Value :=
  let backend := metadata.backend
  let r : Runtime := ⟨id,id,0,backend.name,backend.version,backend.orientation,.absent,
    backend.witnessOrder,.strings assumptions,true⟩
  (MatchRelA4Unsupported.runUnsupported code.body r metadata.input metadata.error cfg parsing).bind
    (queryRow x)

def report (p : Image mir cli) (viaCLI : Bool) (x : Request) (side : Side)
    (error : FrontendError) (cfg : Settings) (parsing : Nat) : Option Value := do
  let metadata ← FailureDispatch.unsupported p.dispatch viaCLI x side error
  let assumptions ← AuxRoute.assumptions p.auxiliary cfg
  assemble p.code metadata assumptions cfg x parsing

def expectedReport (x : Request) (side : Side) (error : FrontendError)
    (cfg : Settings) (parsing : Nat) : Value :=
  let runtime := MatchRelA4BaseReport.invocationRuntime cfg .automata .forward
  let label := (FailureDispatch.expected.caller side).label
  .row [
    .text "1", .text "0.1.2",
    .row [.text runtime.name,.text runtime.version,.text runtime.orientation,.absent],
    .text (Rendering.name x), .status .unsupported, .absent,
    MatchRelA4Unsupported.expectedDiagnostic runtime label error,
    .row [.number 0,.absent,.number 0,.number 0,.number cfg.cap,.number cfg.timeout,.flag cfg.ascii,
      .row ((MatchRelA4Unsupported.earlyTimes parsing parsing).map Value.number)],
    MatchRelA4BaseReport.expectedSemantics runtime cfg]

theorem report_exact (p : Image mir cli) (viaCLI : Bool) (x : Request) (side : Side)
    (error : FrontendError) (cfg : Settings) (parsing : Nat) :
    report p viaCLI x side error cfg parsing =
      if parsing < 2^128 then some (expectedReport x side error cfg parsing) else none := by
  simp only [report,FailureDispatch.unsupported_exact,AuxRoute.assumptions_exact p.auxiliaryBound,
    Bind.bind,Option.bind_some,p.codeExact,assemble,expected_body]
  rw [MatchRelA4Unsupported.unsupported_report_exact]
  split <;> rfl

/-- A syntax failure is returned through the derived From body as Input.
Track the side separately since that information belongs to the caller. -/
inductive Failure where
  | input (side : Side) (error : FrontendError)
  | invalidWitness (value : String)

def Code.intoInput (c : Code) (side : Side) (error : FrontendError) : Option Failure := do
  let frame := [(1,error)]
  let (_,value) ← frame.find? (fun pair => pair.1 == c.errorSource)
  return .input side value

theorem input_exact (p : Image mir cli) (side : Side) (error : FrontendError) :
    p.code.intoInput side error = some (.input side error) := by
  rw [p.codeExact]
  rfl

inductive EarlyReturn where
  | report (value : Value)
  | error (failure : Failure)

def early (p : Image mir cli) (viaCLI : Bool) (cfg : Settings) (x : Request)
    (parsing : Nat) : FrontendFailure → Option EarlyReturn
  | .unsupported side error => (report p viaCLI x side error cfg parsing).map .report
  | .input side error => (p.code.intoInput side error).map .error

theorem early_exact (p : Image mir cli) (viaCLI : Bool) (cfg : Settings) (x : Request)
    (parsing : Nat) (fits : parsing < 2^128) (failure : FrontendFailure) :
    early p viaCLI cfg x parsing failure =
      some (match failure with
      | .unsupported side error => .report (expectedReport x side error cfg parsing)
      | .input side error => .error (.input side error)) := by
  cases failure with
  | input => simp only [early,input_exact,Option.map_some]
  | unsupported => simp only [early,report_exact,ite_eq_left fits,Option.map_some]

def runEarly {pin : Canonical.Capture} {pg : CommandTrace.Program pin}
    (source : FailureTrace.Program pin) (image : Image pin.mir pg.cli) (viaCLI : Bool)
    (cfg : MatchRelG3RawNfa.NativeConfig) (x : Request) (json : Bool)
    (readings : List ClockSites.Reading) : Option EarlyReturn := do
  let failure ← FailureTrace.parse source cfg x
  let timing ← FailureTrace.read source json failure readings
  early image viaCLI cfg.settings x timing.parse failure

theorem parse_fits {failure : FrontendFailure} {readings : List ClockSites.Reading}
    {timing : Delivery.Elapsed} (observed : FailureTrace.ObservedTime failure readings timing) :
    timing.parse < 2^128 := by
  cases observed with
  | malformed => decide
  | unsupported _ _ ordered =>
    exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) ordered.2.2.2

def expectedEarly (x : Request) (cfg : Settings) (parsing : Nat) : FrontendFailure → EarlyReturn
  | .unsupported side error => .report (expectedReport x side error cfg parsing)
  | .input side error => .error (.input side error)

/-- The first parser failure supplies the report or error. The measured
elapsed read supplies its parse timing. A syntax return has no elapsed read. -/
theorem run_early_exact {pin : Canonical.Capture} {pg : CommandTrace.Program pin}
    (source : FailureTrace.Program pin) (image : Image pin.mir pg.cli) (viaCLI : Bool)
    (cfg : MatchRelG3RawNfa.NativeConfig) (x : Request) (json : Bool)
    (readings : List ClockSites.Reading) (width : Observed.InRange x)
    {failure : FrontendFailure} {timing : Delivery.Elapsed}
    (first : Diagnostics.FirstFailure cfg x failure)
    (clock : FailureTrace.ObservedTime failure readings timing) :
    runEarly source image viaCLI cfg x json readings =
      some (expectedEarly x cfg.settings timing.parse failure) := by
  simp only [runEarly,(FailureTrace.parse_iff source cfg x failure width).mpr first,
    Bind.bind,Option.bind_some,(FailureTrace.read_iff source json).mpr clock]
  cases failure with
  | input side error =>
    exact early_exact image viaCLI cfg.settings x _ (parse_fits clock) (.input side error)
  | unsupported side error =>
    exact early_exact image viaCLI cfg.settings x _ (parse_fits clock) (.unsupported side error)

theorem planned_early {pin : Canonical.Capture} {pg : CommandTrace.Program pin}
    (source : FailureTrace.Program pin) (image : Image pin.mir pg.cli) (viaCLI : Bool)
    {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
    {readings : List ClockSites.Reading} {plan : FailureTrace.Plan}
    (planned : FailureTrace.plan source svc argv fs readings = some plan) :
    runEarly source image viaCLI plan.start.cfg plan.request plan.options.json readings =
      some (expectedEarly plan.request plan.start.cfg.settings plan.elapsed.parse plan.failure) := by
  have h := (FailureTrace.plan_iff source).mp planned
  exact run_early_exact source image viaCLI _ _ plan.options.json readings h.ready.width h.first h.clock

end RegexRel.SourceRelation.Checked.CallerReport
