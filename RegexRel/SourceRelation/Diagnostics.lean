module

public import RegexRel.SourceRelation.AnalysisEntry
public import RegexRel.SourceRelation.Publication
public import RegexRel.SourceMatch.ParseControls

@[expose] public section

namespace RegexRel.SourceRelation.Diagnostics

open RelationModel (Request)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open MatchRelG3CliControl (Frontend AnalysisError)
open RustNfaArena (Resources)
open RustSearchExpand (ObservationSupply)
open SourceMatch
open SourceMatch.Emit (Action Script Trace Receipt Fault body calls play observe stream)
open MatchJSON (Phases Text Fragment lit dec sum fixed stringField marker rendering total
  apart clear clear_cons assumptions assumptions_clean leftCount leftCount_clean visits visits_clean
  moves moves_clean copied limits copied_clean times times_clean number assembled ending finalize finalize_eq)
open Publication (Options)

def diagnosticBodies : List Pin.Body := [
  ⟨73830, "fn analyze_binary_with_backend(_1: Query, _2: &str, _3: &str, _4: &Config, _5: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {", [
    ⟨16, r###"        _23 = move ((_20 as Err).0: parser::FrontendError);
        _29 = const "left";
        _31 = &_18;
        _30 = Instant::elapsed(move _31) -> [return: bb18, unwind unreachable];
"###⟩,
    ⟨18, r###"        _28 = unsupported_report(copy _1, move _29, copy _23, copy _4, move _30, copy _5) -> [return: bb19, unwind unreachable];
"###⟩,
    ⟨19, r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _28);
        goto -> bb61;
"###⟩,
    ⟨20, r###"        _0 = Result::<report::Report, AnalyzeError>::Err(move _33);
        goto -> bb61;
"###⟩,
    ⟨25, r###"        _38 = move ((_35 as Err).0: parser::FrontendError);
        _44 = const "right";
        _46 = &_18;
        _45 = Instant::elapsed(move _46) -> [return: bb27, unwind unreachable];
"###⟩,
    ⟨27, r###"        _43 = unsupported_report(copy _1, move _44, copy _38, copy _4, move _45, copy _5) -> [return: bb28, unwind unreachable];
"###⟩,
    ⟨28, r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _43);
        goto -> bb60;
"###⟩,
    ⟨29, r###"        _0 = Result::<report::Report, AnalyzeError>::Err(move _48);
        goto -> bb60;
"###⟩
  ]⟩,
  ⟨74374, "fn analyze_empty_with_backend(_1: &str, _2: &Config, _3: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {", [
    ⟨7, r###"        _9 = move ((_6 as Err).0: parser::FrontendError);
        _15 = Query::Empty;
        _16 = const "regex";
        _18 = &_4;
        _17 = Instant::elapsed(move _18) -> [return: bb9, unwind unreachable];
"###⟩,
    ⟨9, r###"        _14 = unsupported_report(move _15, move _16, copy _9, copy _2, move _17, copy _3) -> [return: bb10, unwind unreachable];
"###⟩,
    ⟨10, r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _14);
        goto -> bb34;
"###⟩,
    ⟨11, r###"        _0 = Result::<report::Report, AnalyzeError>::Err(move _20);
        goto -> bb34;
"###⟩
  ]⟩,
  ⟨11135, "const analyze_binary_with_backend::promoted[0]: &FrontendErrorKind = {", [
    ⟨0, r###"        _1 = FrontendErrorKind::Unsupported;
        _0 = &_1;
        return;
"###⟩
  ]⟩,
  ⟨11146, "const analyze_binary_with_backend::promoted[1]: &FrontendErrorKind = {", [
    ⟨0, r###"        _1 = FrontendErrorKind::Unsupported;
        _0 = &_1;
        return;
"###⟩
  ]⟩,
  ⟨11410, "const analyze_empty_with_backend::promoted[0]: &FrontendErrorKind = {", [
    ⟨0, r###"        _1 = FrontendErrorKind::Unsupported;
        _0 = &_1;
        return;
"###⟩
  ]⟩,
  ⟨16017, "fn unsupported_report(_1: Query, _2: &str, _3: FrontendError, _4: &Config, _5: Duration, _6: &dyn RelationBackend) -> report::Report {", [
    ⟨0, r###"        _9 = <dyn RelationBackend as RelationBackend>::name(copy _6) -> [return: bb1, unwind unreachable];
"###⟩,
    ⟨1, r###"        _8 = <str as ToOwned>::to_owned(copy _9) -> [return: bb2, unwind unreachable];
"###⟩,
    ⟨2, r###"        _11 = <dyn RelationBackend as RelationBackend>::version(copy _6) -> [return: bb3, unwind unreachable];
"###⟩,
    ⟨3, r###"        _10 = <str as ToOwned>::to_owned(copy _11) -> [return: bb4, unwind unreachable];
"###⟩,
    ⟨4, r###"        _13 = <dyn RelationBackend as RelationBackend>::orientation(copy _6) -> [return: bb5, unwind unreachable];
"###⟩,
    ⟨5, r###"        _12 = <str as ToOwned>::to_owned(copy _13) -> [return: bb6, unwind unreachable];
"###⟩,
    ⟨6, r###"        _14 = std::option::Option::<OrientationSelection>::None;
        _7 = BackendInfo { name: move _8, version: move _10, orientation: move _12, orientation_selection: move _14 };
        _15 = Verdict::Unsupported;
        _16 = std::option::Option::<Witness>::None;
        _19 = const "RR_UNSUPPORTED";
        _18 = <str as ToOwned>::to_owned(move _19) -> [return: bb7, unwind unreachable];
"###⟩,
    ⟨7, r###"        _21 = &(_3.1: std::string::String);
        _20 = <std::string::String as Clone>::clone(move _21) -> [return: bb8, unwind unreachable];
"###⟩,
    ⟨8, r###"        _23 = <str as ToOwned>::to_owned(copy _2) -> [return: bb9, unwind unreachable];
"###⟩,
    ⟨9, r###"        _22 = std::option::Option::<std::string::String>::Some(move _23);
        _24 = std::option::Option::<FrontendError>::Some(copy _3);
        _25 = assumptions(copy _4) -> [return: bb10, unwind unreachable];
"###⟩,
    ⟨10, r###"        _17 = Diagnostic { id: move _18, message: move _20, input: move _22, error: move _24, assumptions: move _25 };
        _27 = std::option::Option::<usize>::None;
        _28 = copy ((*_4).1: usize);
        _29 = copy ((*_4).2: u64);
        _30 = copy ((*_4).0: config::Alphabet);
        _34 = &_5;
        _33 = Duration::as_millis(move _34) -> [return: bb11, unwind unreachable];
"###⟩,
    ⟨11, r###"        _35 = <Timings as Default>::default() -> [return: bb12, unwind unreachable];
"###⟩,
    ⟨12, r###"        _32 = Timings { parsing_ms: move _33, automata_build_ms: copy (_35.1: u128), backend_ms: copy (_35.2: u128), witness_extraction_ms: copy (_35.3: u128), witness_validation_ms: copy (_35.4: u128), rendering_ms: copy (_35.5: u128), total_ms: copy (_35.6: u128) };
        _37 = &mut _32;
        _36 = Timings::refresh_total(move _37) -> [return: bb13, unwind unreachable];
"###⟩,
    ⟨13, r###"        _31 = move _32;
        _26 = Statistics { left_nfa_states: const 0_usize, right_nfa_states: move _27, visited_product_states: const 0_usize, generated_transitions: const 0_usize, max_product_states: move _28, timeout_ms: move _29, alphabet: move _30, timings: move _31 };
        _38 = semantics(copy _4, copy _6) -> [return: bb14, unwind unreachable];
"###⟩,
    ⟨14, r###"        _0 = report::Report { schema_version: const "1", tool_version: const "0.1.2", backend: move _7, query: copy _1, verdict: move _15, witness: move _16, diagnostic: move _17, statistics: move _26, semantics: move _38 };
        return;
"###⟩
  ]⟩
]

/-- Selected source rows supplement the common analysis entry pin with the
guard constants, literal operand sides, and early report constructor. -/
def check (mir : String) : Bool :=
  diagnosticBodies.all (fun b => b.check (Artifact.rows mir))

theorem pinned_row {mir : String} (checked : check mir = true)
    {b : Pin.Body} (included : b ∈ diagnosticBodies) {block : Pin.Block} (present : block ∈ b.blocks) :
    ∃ rows, b.select (Artifact.rows mir) = some rows ∧
      block.select (Artifact.rows rows) = some block.body :=
  Pin.checked_block (List.all_eq_true.mp checked _ included) present

def sideName : Side → String
  | .regex => "regex"
  | .left => "left"
  | .right => "right"

def diagnosticError (error : FrontendError) : AnalysisError :=
  .frontend ⟨(match error.kind with | .syntax => .syntax | .unsupported => .unsupported),
    error.location.start, error.location.stop, error.message, error.hint⟩

def malformedBytes (error : FrontendError) : ByteArray :=
  TextOut.diagnosticBytes [] (diagnosticError error)

theorem malformed_utf8 (error : FrontendError) : (malformedBytes error).IsValidUTF8 :=
  TextOut.diagnostic_utf8 ..

def parsePhases (opts : Options) : Phases := ⟨opts.phases.parse, 0, 0, 0, 0⟩

def unsupportedHeading (side : Side) (error : FrontendError) : Text :=
  lit "UNSUPPORTED\nreason: " ++ lit error.message ++ lit "\ninput: " ++ lit (sideName side) ++
    lit "\nlocation: bytes " ++ dec error.location.start ++ lit ".." ++ dec error.location.stop ++ ['\n'] ++
    (match error.hint with
    | none => []
    | some hint => lit "hint: " ++ lit hint ++ ['\n'])

def unsupportedStats (cfg : NativeConfig) : Text :=
  lit "states: left=0, right=-, product=0 / " ++ dec cfg.cap.toNat ++
    lit "; transitions=0; timeout=" ++ dec cfg.deadline.toNat ++ lit " ms\n"

def unsupportedText (cfg : NativeConfig) (side : Side) (error : FrontendError) (opts : Options) : Text :=
  MatchText.finishText (parsePhases opts) opts.rendering
    (if opts.stats then (unsupportedHeading side error ++ unsupportedStats cfg) ++ (MatchText.slot ++ ['\n'])
     else unsupportedHeading side error)

theorem unsupported_detailed (cfg : NativeConfig) (side : Side) (error : FrontendError)
    (opts : Options) (stats : opts.stats = true) :
    unsupportedText cfg side error opts =
      (unsupportedHeading side error ++ unsupportedStats cfg) ++
        (MatchText.timing (parsePhases opts) opts.rendering ++ ['\n']) := by
  simp only [unsupportedText, stats, ↓reduceIte, MatchText.finishText, MatchText.stats_replace]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem apart_final {p xs : Text} {old new : Char} (fresh : new ∉ p)
    (original : apart p (xs ++ [old]) = true) : apart p (xs ++ [new]) = true := by
  induction xs generalizing p with
  | nil =>
    cases p with
    | nil => contradiction
    | cons head tail =>
      have distinct : head ≠ new := by
        intro eq
        subst head
        exact fresh (by simp)
      simp [apart, distinct]
  | cons head rest ih =>
    cases p with
    | nil => contradiction
    | cons first later =>
      by_cases same : first = head
      · simp only [List.cons_append, apart, same, ↓reduceIte] at original ⊢
        exact ih (fun mem => fresh (List.mem_cons_of_mem _ mem)) original
      · simp [apart, same]

theorem clear_final {p xs : Text} {old new : Char} (fresh : new ∉ p)
    (original : clear p (xs ++ [old]) = true) : clear p (xs ++ [new]) = true := by
  induction xs with
  | nil => exact (clear_cons ..).mpr ⟨apart_final (xs := []) fresh ((clear_cons ..).mp original).1, rfl⟩
  | cons head rest ih =>
    obtain ⟨one, later⟩ := (clear_cons p head (rest ++ [old])).mp original
    exact (clear_cons ..).mpr ⟨apart_final (xs := head :: rest) fresh one, ih later⟩

def hintJSON : Option String → MatchJSON.Fragment
  | none => fixed "null\n" (by decide +kernel)
  | some hint => ⟨MatchJSON.quoted hint ++ ['\n'],
      clear_final (by decide : '\n' ∉ marker rendering) (stringField hint).safe.1,
      clear_final (by decide : '\n' ∉ marker total) (stringField hint).safe.2⟩

def unsupportedPrefix (cfg : NativeConfig) (x : Request) (side : Side)
    (error : FrontendError) (opts : Options) : MatchJSON.Fragment :=
  let s := cfg.settings
  Rendering.join [
    Rendering.lead, stringField (Rendering.name x),
    fixed "\n  \"verdict\": \"UNSUPPORTED\",\n  \"diagnostic\": {\n    \"id\": \"RR_UNSUPPORTED\",\n    \"message\": "
      (by decide +kernel),
    stringField error.message, fixed "\n    \"input\": " (by decide +kernel), stringField (sideName side),
    fixed "\n    \"error\": {\n      \"kind\": " (by decide +kernel), stringField error.kind.label,
    fixed "\n      \"message\": " (by decide +kernel), stringField error.message,
    fixed "\n      \"span_start\": " (by decide +kernel), number error.location.start,
    fixed ",\n      \"span_end\": " (by decide +kernel), number error.location.stop,
    fixed ",\n      \"hint\": " (by decide +kernel), hintJSON error.hint,
    fixed "    },\n" (by decide +kernel), ⟨assumptions.emit s, assumptions_clean _⟩,
    ⟨leftCount.emit 0, leftCount_clean _⟩, ⟨visits.emit 0, visits_clean _⟩, ⟨moves.emit 0, moves_clean _⟩,
    ⟨copied.emit (limits s), copied_clean _⟩, ⟨times.emit (parsePhases opts), times_clean _⟩,
    fixed "\n      " (by decide +kernel)]

def unsupportedJSON (cfg : NativeConfig) (x : Request) (side : Side)
    (error : FrontendError) (opts : Options) (ms : Nat) : Text :=
  assembled (unsupportedPrefix cfg x side error opts) ms (sum (parsePhases opts) ms)
    ('\n' :: ending.emit cfg.dot)

theorem unsupported_refreshed (cfg : NativeConfig) (x : Request) (side : Side)
    (error : FrontendError) (opts : Options) (old ms : Nat) :
    finalize (parsePhases opts) old ms (unsupportedJSON cfg x side error opts old) =
      some (unsupportedJSON cfg x side error opts ms) :=
  finalize_eq _ _ _ _ _

def unsupportedBytes (cfg : NativeConfig) (x : Request) (side : Side)
    (error : FrontendError) (opts : Options) : ByteArray :=
  MatchCLI.utf (if opts.json then unsupportedJSON cfg x side error opts opts.rendering
    else unsupportedText cfg side error opts)

def unsupportedCode (cfg : NativeConfig) (opts : Options) : UInt8 :=
  if MatchCLI.fails opts.ci.rule .unsupported then UInt8.ofNat cfg.ciExit.toInt.toNat else 0

theorem unsupported_policy (cfg : NativeConfig) (opts : Options)
    (same : cfg.ciExit.toInt.toNat = opts.ci.value) :
    unsupportedCode cfg opts = MatchCLI.exitCode opts.ci .unsupported := by
  simp [unsupportedCode, MatchCLI.exitCode, same]

theorem unsupported_ordinary_exit (cfg : NativeConfig) (opts : Options)
    (same : cfg.ciExit.toInt.toNat = opts.ci.value) :
    unsupportedCode cfg opts ≠ 0 ↔ opts.ci.rule = .unknown ∨ opts.ci.rule = .nonYes := by
  rw [unsupported_policy cfg opts same, MatchCLI.exit_failure]
  cases rule : opts.ci.rule <;> simp [MatchCLI.fails]

def publication (cfg : NativeConfig) (x : Request) (opts : Options) : FrontendFailure → Script
  | .input _ error => .step .analyze fun _ => Emit.reject 2 (malformedBytes error)
  | .unsupported side error => .step .analyze fun _ =>
    .step (.render opts.json) fun _ =>
      .step (.write (body opts.json) (unsupportedBytes cfg x side error opts)) fun _ =>
        .step (.policy opts.ci.rule .unsupported) fun _ => .exit (unsupportedCode cfg opts)

theorem malformed_calls (cfg : NativeConfig) (x : Request) (opts : Options)
    (side : Side) (error : FrontendError) :
    calls (publication cfg x opts (.input side error)) = [.analyze, .write .diagnostic (malformedBytes error)] :=
  rfl

theorem unsupported_calls (cfg : NativeConfig) (x : Request) (opts : Options)
    (side : Side) (error : FrontendError) :
    calls (publication cfg x opts (.unsupported side error)) =
      [.analyze, .render opts.json, .write (body opts.json) (unsupportedBytes cfg x side error opts),
        .policy opts.ci.rule .unsupported] :=
  rfl

theorem malformed_returns {cfg : NativeConfig} {x : Request} {opts : Options} {side : Side}
    {error : FrontendError} {io : Emit.Service} (ok : (io .diagnostic (malformedBytes error)).fault = none) :
    observe (play io (publication cfg x opts (.input side error))) =
      some ⟨2, ByteArray.empty, (io .diagnostic (malformedBytes error)).bytes (malformedBytes error)⟩ := by
  cases h : io .diagnostic (malformedBytes error) <;>
    simp [publication, Emit.reject, play, Emit.response, h, Emit.Trace.push, observe, stream,
      Emit.Site.channel, Receipt.fault] at ok ⊢

theorem unsupported_returns {cfg : NativeConfig} {x : Request} {opts : Options} {side : Side}
    {error : FrontendError} {io : Emit.Service}
    (ok : (io (body opts.json) (unsupportedBytes cfg x side error opts)).fault = none) :
    let bytes := unsupportedBytes cfg x side error opts
    observe (play io (publication cfg x opts (.unsupported side error))) =
      some ⟨unsupportedCode cfg opts, (io (body opts.json) bytes).bytes bytes, ByteArray.empty⟩ := by
  cases h : io (body opts.json) (unsupportedBytes cfg x side error opts) <;>
    simp [publication, play, Emit.response, h, Emit.Trace.push, observe, stream, Emit.body_stdout,
      Receipt.fault] at ok ⊢

theorem malformed_aborted {cfg : NativeConfig} {x : Request} {opts : Options} {side : Side}
    {error : FrontendError} {io : Emit.Service} {fault : Fault} {n : Nat}
    (bad : io .diagnostic (malformedBytes error) = .abort fault n) :
    let trace := play io (publication cfg x opts (.input side error))
    trace.stop = .abort fault ∧ observe trace = none ∧
      stream .stderr trace.events = (malformedBytes error).extract 0 n ∧
      stream .stdout trace.events = ByteArray.empty := by
  simp [publication, Emit.reject, play, Emit.response, bad, Emit.Trace.push, observe, stream,
    Emit.Site.channel, Receipt.fault, Receipt.bytes]

theorem unsupported_aborted {cfg : NativeConfig} {x : Request} {opts : Options} {side : Side}
    {error : FrontendError} {io : Emit.Service} {fault : Fault} {n : Nat}
    (bad : io (body opts.json) (unsupportedBytes cfg x side error opts) = .abort fault n) :
    let trace := play io (publication cfg x opts (.unsupported side error))
    trace.stop = .abort fault ∧ observe trace = none ∧
      stream .stdout trace.events = (unsupportedBytes cfg x side error opts).extract 0 n ∧
      stream .stderr trace.events = ByteArray.empty ∧ trace.events.length = 3 := by
  simp [publication, play, Emit.response, bad, Emit.Trace.push, observe, stream, Emit.body_stdout,
    Receipt.fault, Receipt.bytes]

def analyze (mir : String) (route : Route) (cfg : NativeConfig)
    (leftReserve rightReserve : Resources) (clock : ObservationSupply) : Request → Option AnalysisReturn
  | .empty pattern => analyzeEmpty mir route cfg pattern leftReserve clock
  | .pair k left right => analyzeBinary mir route cfg k left right leftReserve rightReserve clock

/-- The failing operand, its exact parser result, and the successful prior
operand when failure belongs to the right. -/
def FirstFailure (cfg : NativeConfig) : Request → FrontendFailure → Prop
  | .empty pattern, rejected =>
    ∃ error, Parse.run cfg pattern = .error error ∧ rejected = frontendFailure .regex error
  | .pair _ left right, rejected =>
    (∃ error, Parse.run cfg left = .error error ∧ rejected = frontendFailure .left error) ∨
    (∃ tree error, Parse.run cfg left = .ok tree ∧ Parse.run cfg right = .error error ∧
      rejected = frontendFailure .right error)

private theorem finish_other (cfg : NativeConfig) (clock : ObservationSupply)
    (built : RegexAbsenceCertificate.Prepared) (failure : FrontendFailure) :
    finish cfg clock built ≠ some (.frontend failure) := by
  unfold finish
  cases h : attemptPrepared built cfg.cap.toNat cfg.deadline.toNat clock with
  | none => simp
  | some result => cases result <;> simp

theorem analysis_iff (mir : String) (route : Route) (cfg : NativeConfig)
    (leftReserve rightReserve : Resources) (clock : ObservationSupply)
    (x : Request) (failure : FrontendFailure) :
    analyze mir route cfg leftReserve rightReserve clock x = some (.frontend failure) ↔
      gate mir route cfg = true ∧ FirstFailure cfg x failure := by
  cases enabled : gate mir route cfg
  · cases x <;> simp [analyze, analyzeEmpty, analyzeBinary, enabled]
  · cases x with
    | empty pattern =>
      cases parsed : Parse.run cfg pattern with
      | error error =>
        simp [analyze, analyzeEmpty, enabled, parsed, FirstFailure, eq_comm]
      | ok tree =>
        cases built : buildOne leftReserve tree with
        | none => simp [analyze, analyzeEmpty, enabled, parsed, built, FirstFailure]
        | some b =>
          simp [analyze, analyzeEmpty, enabled, parsed, built, FirstFailure, finish_other]
    | pair k left right =>
      cases first : Parse.run cfg left with
      | error error =>
        simp [analyze, analyzeBinary, enabled, first, FirstFailure,
          left_failure_precedes _ _ _ _ first, eq_comm]
      | ok tree =>
        cases second : Parse.run cfg right with
        | error error =>
          simp [analyze, analyzeBinary, enabled, first, second, FirstFailure,
            right_failure_follows _ _ _ _ _ first second, eq_comm]
        | ok other =>
          have parsed := (parse_pair_ok cfg left right tree other).mpr ⟨first, second⟩
          cases built : buildPair k leftReserve rightReserve (tree,other) with
          | none => simp [analyze, analyzeBinary, enabled, first, second, parsed, built, FirstFailure]
          | some b =>
            simp [analyze, analyzeBinary, enabled, first, second, parsed, built, FirstFailure, finish_other]

structure Result where
  request : Request
  failure : FrontendFailure
  trace : Trace

/-- Runs the diagnostic exits after ordinary option and configuration
handling and before any report or graph operation on a rejected operand. -/
def process (mir : String) (route : Route) (cfg : NativeConfig) (leftReserve rightReserve : Resources)
    (clock : ObservationSupply) (args : List String) (opts : Options) (io : Emit.Service) : Option Result := do
  if !check mir then none else
    let x ← Dispatch.read args
    match ← analyze mir route cfg leftReserve rightReserve clock x with
    | .frontend rejected => pure ⟨x, rejected, play io (publication cfg x opts rejected)⟩
    | _ => none

theorem process_iff {mir : String} {route : Route} {cfg : NativeConfig}
    {leftReserve rightReserve : Resources} {clock : ObservationSupply} {args : List String}
    {opts : Options} {io : Emit.Service} {r : Result} :
    process mir route cfg leftReserve rightReserve clock args opts io = some r ↔
      check mir = true ∧ gate mir route cfg = true ∧
      args = Dispatch.tokens r.request ∧ FirstFailure cfg r.request r.failure ∧
      r.trace = play io (publication cfg r.request opts r.failure) := by
  unfold process
  cases checked : check mir with
  | false => simp
  | true =>
    constructor
    · intro ran
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
      obtain ⟨x, read, further⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨outcome, received, selected⟩ := Option.bind_eq_some_iff.mp further
      cases outcome with
      | invalidWitness | success => contradiction
      | frontend failure =>
        obtain rfl := (Option.some.inj selected).symm
        obtain ⟨gate, first⟩ := (analysis_iff ..).mp received
        exact ⟨rfl, gate, (Dispatch.read_exact ..).mp read, first, rfl⟩
    · rintro ⟨_, enabled, args, first, trail⟩
      have reached := (analysis_iff mir route cfg leftReserve rightReserve clock r.request r.failure).mpr
        ⟨enabled, first⟩
      rcases r with ⟨x, error, trace⟩
      simp only at args trail reached
      subst args trace
      simp [Dispatch.read_tokens, reached]

theorem selected_error_fields {cfg : NativeConfig} {x : Request} {failure : FrontendFailure}
    (h : FirstFailure cfg x failure) :
    ∃ side pattern error, failure = frontendFailure side error ∧ Parse.Rejected cfg pattern error ∧
      match x, side with
      | .empty p, .regex => p = pattern
      | .pair _ l _, .left => l = pattern
      | .pair _ l r, .right => r = pattern ∧ ∃ tree, Parse.run cfg l = .ok tree
      | _, _ => False := by
  cases x with
  | empty p =>
    obtain ⟨e, ran, same⟩ := h
    exact ⟨.regex,p,e,same,Parse.on_failure _ _ _ ran,rfl⟩
  | pair k l r =>
    rcases h with ⟨e, ran, same⟩ | ⟨tree,e,first,ran,same⟩
    · exact ⟨.left,l,e,same,Parse.on_failure _ _ _ ran,rfl⟩
    · exact ⟨.right,r,e,same,Parse.on_failure _ _ _ ran,rfl,tree,first⟩

/-- A delivered diagnostic is tied to the precise rejected source operand by
the same process execution that chose the output stream. -/
theorem delivered {mir : String} {route : Route} {cfg : NativeConfig}
    {leftReserve rightReserve : Resources} {clock : ObservationSupply} {args : List String}
    {opts : Options} {io : Emit.Service} {r : Result}
    (ran : process mir route cfg leftReserve rightReserve clock args opts io = some r)
    (sent : match r.failure with
      | .input _ error => io .diagnostic (malformedBytes error) = .delivered
      | .unsupported side error => io (body opts.json) (unsupportedBytes cfg r.request side error opts) = .delivered) :
    FirstFailure cfg r.request r.failure ∧
      observe r.trace = some (match r.failure with
        | .input _ error => ⟨2, ByteArray.empty, malformedBytes error⟩
        | .unsupported side error =>
          ⟨unsupportedCode cfg opts, unsupportedBytes cfg r.request side error opts, ByteArray.empty⟩) := by
  obtain ⟨_, _, _, first, trail⟩ := process_iff.mp ran
  refine ⟨first, ?_⟩
  rw [trail]
  cases kind : r.failure with
  | input side error =>
    simp only [kind] at sent
    have out := malformed_returns (cfg := cfg) (x := r.request) (opts := opts) (side := side) (error := error) (io := io)
      (by rw [sent]; rfl)
    simpa [sent, Receipt.bytes] using out
  | unsupported side error =>
    simp only [kind] at sent
    have out := unsupported_returns (cfg := cfg) (x := r.request) (opts := opts) (side := side) (error := error) (io := io)
      (by rw [sent]; rfl)
    simpa [sent, Receipt.bytes] using out

theorem malformed_short {cfg : NativeConfig} {x : Request} {opts : Options} {side : Side}
    {error : FrontendError} {io : Emit.Service} {n : Nat} (short : io .diagnostic (malformedBytes error) = .short n)
    (proper : n < (malformedBytes error).size) :
    observe (play io (publication cfg x opts (.input side error))) =
      some ⟨2, ByteArray.empty, (malformedBytes error).extract 0 n⟩ ∧
      (malformedBytes error).extract 0 n ≠ malformedBytes error := by
  refine ⟨?_, (Emit.short_size (malformedBytes error) proper).2⟩
  simpa [short, Receipt.bytes] using
    (malformed_returns (cfg := cfg) (x := x) (opts := opts) (side := side) (error := error) (io := io) (by rw [short]; rfl))

theorem unsupported_short {cfg : NativeConfig} {x : Request} {opts : Options} {side : Side}
    {error : FrontendError} {io : Emit.Service} {n : Nat}
    (short : io (body opts.json) (unsupportedBytes cfg x side error opts) = .short n)
    (proper : n < (unsupportedBytes cfg x side error opts).size) :
    let bytes := unsupportedBytes cfg x side error opts
    observe (play io (publication cfg x opts (.unsupported side error))) =
      some ⟨unsupportedCode cfg opts, bytes.extract 0 n, ByteArray.empty⟩ ∧ bytes.extract 0 n ≠ bytes := by
  refine ⟨?_, (Emit.short_size (unsupportedBytes cfg x side error opts) proper).2⟩
  simpa [short, Receipt.bytes] using
    (unsupported_returns (cfg := cfg) (x := x) (opts := opts) (side := side) (error := error) (io := io) (by rw [short]; rfl))

namespace Controls

open SourceMatch.Parse.Controls (standard)

def syntaxError : FrontendError :=
  ⟨.syntax, "unexpected character ')'", ⟨2,3⟩, some MatchCLI.fallback⟩

def unsupportedError : FrontendError :=
  ⟨.unsupported, MatchCLI.unsupportedEscape 'q', ⟨1,3⟩, some (MatchCLI.hint .escape)⟩

def badSyntax : String := "a^)"
def badEscape : String := r#"[\q-\"#

theorem malformed_precedes_unsupported (k : RustSearchMachine.ProductQuery) :
    FirstFailure standard (.pair k badSyntax badEscape) (.input .left syntaxError) :=
  .inl ⟨syntaxError, SourceMatch.Parse.Controls.validation_priority, rfl⟩

theorem unsupported_precedes_malformed (k : RustSearchMachine.ProductQuery) :
    FirstFailure standard (.pair k badEscape badSyntax) (.unsupported .left unsupportedError) :=
  .inl ⟨unsupportedError, SourceMatch.Parse.Controls.bad_range_escape _, rfl⟩

private theorem good_pattern : ∃ tree, Parse.run standard "|a|" = .ok tree :=
  Exists.elim ((SourceMatch.Parse.Controls.observed_ok _ _ _).mp
    SourceMatch.Parse.Controls.empty_alternatives) (fun t h => ⟨t,h.1⟩)

theorem right_operand_wins_after_success (k : RustSearchMachine.ProductQuery) :
    FirstFailure standard (.pair k "|a|" badEscape) (.unsupported .right unsupportedError) ∧
    FirstFailure standard (.pair k "|a|" badSyntax) (.input .right syntaxError) := by
  obtain ⟨tree, parsed⟩ := good_pattern
  exact ⟨.inr ⟨tree, unsupportedError, parsed, SourceMatch.Parse.Controls.bad_range_escape _, rfl⟩,
    .inr ⟨tree, syntaxError, parsed, SourceMatch.Parse.Controls.validation_priority, rfl⟩⟩

theorem empty_uses_regex_label :
    FirstFailure standard (.empty badEscape) (.unsupported .regex unsupportedError) :=
  ⟨unsupportedError, SourceMatch.Parse.Controls.bad_range_escape _, rfl⟩

theorem swapped_side_rejected :
    ¬ FirstFailure standard (.pair .inclusion badEscape badSyntax) (.unsupported .right unsupportedError) := by
  simp [FirstFailure, badEscape, SourceMatch.Parse.Controls.bad_range_escape, frontendFailure, unsupportedError]

end Controls

end RegexRel.SourceRelation.Diagnostics
