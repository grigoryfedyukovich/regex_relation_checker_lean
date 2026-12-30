import RegexRel.OneReader.ReportHelpers
import RegexRel.OneReader.Refresh

/-! The pinned base report constructor and its linked default, timing, and
semantics bodies execute in separate frames on the shared value store. -/
namespace RegexRel.OneReader.BaseReport

open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)
open MatchRelA4BaseReport (Runtime Value expectedReport pinnedBase runBase base_report_exact)
open MatchRelA4MatchReport (BaseArguments Query modelBase)
open MatchRelA4ReportLeaves (timingFields)
open MatchJSON (Settings)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

abbrev Input (Backend : Type) := BaseArguments Settings Nat Backend
abbrev OpaqueValue := Value → Val

private def loc (n : Nat) (path : List Step := []) : Loc := ⟨n, path⟩
private def arg (n : Nat) (path : List Step := []) : Arg := .at (loc n path)
private def assign (n : Nat) (rhs : Rhs) : Loc × Rhs := (loc n, rhs)
private def read_ (n : Nat) (a : Arg) : Loc × Rhs := assign n (.use a)
private def borrow (dest source : Nat) : Loc × Rhs := assign dest (.ref (loc source))
private def call (dest : Nat) (name : String) (args : List Arg) (next : Nat)
    (assignments : List (Loc × Rhs) := []) : Code :=
  ⟨assignments, .call (loc dest) name args next⟩

def body : CheckedBody where
  capture := ⟨15872, 15922,
    "fn base_report(_1: Query, _2: Verdict, _3: std::option::Option<Witness>, _4: &str, _5: &str, _6: usize, _7: std::option::Option<usize>, _8: BackendResult, _9: &Config, _10: Duration, _11: Duration, _12: &dyn RelationBackend) -> report::Report {",
    [(["_15 = &_10;"],
      "_14 = Duration::as_millis(move _15) -> [return: bb1, unwind unreachable];"),
     (["_17 = &_11;"],
      "_16 = Duration::as_millis(move _17) -> [return: bb2, unwind unreachable];"),
     (["_18 = copy (_8.5: u128);",
       "_19 = copy (_8.6: u128);"],
      "_20 = <Timings as Default>::default() -> [return: bb3, unwind unreachable];"),
     (["_13 = Timings { parsing_ms: move _14, automata_build_ms: move _16, backend_ms: move _18, witness_extraction_ms: move _19, witness_validation_ms: copy (_20.4: u128), rendering_ms: copy (_20.5: u128), total_ms: copy (_20.6: u128) };",
       "_22 = &mut _13;"],
      "_21 = Timings::refresh_total(move _22) -> [return: bb4, unwind unreachable];"),
     ([],
      "_25 = <dyn RelationBackend as RelationBackend>::name(copy _12) -> [return: bb5, unwind unreachable];"),
     ([],
      "_24 = <str as ToOwned>::to_owned(copy _25) -> [return: bb6, unwind unreachable];"),
     ([],
      "_27 = <dyn RelationBackend as RelationBackend>::version(copy _12) -> [return: bb7, unwind unreachable];"),
     ([],
      "_26 = <str as ToOwned>::to_owned(copy _27) -> [return: bb8, unwind unreachable];"),
     ([],
      "_29 = <dyn RelationBackend as RelationBackend>::orientation(copy _12) -> [return: bb9, unwind unreachable];"),
     ([],
      "_28 = <str as ToOwned>::to_owned(copy _29) -> [return: bb10, unwind unreachable];"),
     ([],
      "_30 = <dyn RelationBackend as RelationBackend>::orientation_selection(copy _12) -> [return: bb11, unwind unreachable];"),
     (["_23 = BackendInfo { name: move _24, version: move _26, orientation: move _28, orientation_selection: move _30 };"],
      "_32 = <str as ToOwned>::to_owned(copy _4) -> [return: bb12, unwind unreachable];"),
     ([],
      "_33 = <str as ToOwned>::to_owned(copy _5) -> [return: bb13, unwind unreachable];"),
     (["_34 = std::option::Option::<std::string::String>::None;",
       "_35 = std::option::Option::<FrontendError>::None;"],
      "_36 = assumptions(copy _9) -> [return: bb14, unwind unreachable];"),
     (["_31 = Diagnostic { id: move _32, message: move _33, input: move _34, error: move _35, assumptions: move _36 };",
       "_38 = copy (_8.3: usize);",
       "_39 = copy (_8.4: usize);",
       "_40 = copy ((*_9).1: usize);",
       "_41 = copy ((*_9).2: u64);",
       "_42 = copy ((*_9).0: config::Alphabet);",
       "_43 = move _13;",
       "_37 = Statistics { left_nfa_states: copy _6, right_nfa_states: copy _7, visited_product_states: move _38, generated_transitions: move _39, max_product_states: move _40, timeout_ms: move _41, alphabet: move _42, timings: move _43 };"],
      "_44 = semantics(copy _9, copy _12) -> [return: bb15, unwind unreachable];"),
     (["_0 = report::Report { schema_version: const \"1\", tool_version: const \"0.1.2\", backend: move _23, query: copy _1, verdict: copy _2, witness: copy _3, diagnostic: move _31, statistics: move _37, semantics: move _44 };"],
      "drop(_8) -> [return: bb16, unwind unreachable];"),
     ([],
      "return;")]⟩
  code :=
    [call 14 "Duration::as_millis" [arg 15] 1 [borrow 15 10],
     call 16 "Duration::as_millis" [arg 17] 2 [borrow 17 11],
     call 20 "<Timings as Default>::default" [] 3
       [read_ 18 (arg 8 [.field 5]), read_ 19 (arg 8 [.field 6])],
     call 21 "Timings::refresh_total" [arg 22] 4
       [assign 13 (.make "Timings" [arg 14, arg 16, arg 18, arg 19,
         arg 20 [.field 4], arg 20 [.field 5], arg 20 [.field 6]]), borrow 22 13],
     call 25 "<dyn RelationBackend as RelationBackend>::name" [arg 12] 5,
     call 24 "<str as ToOwned>::to_owned" [arg 25] 6,
     call 27 "<dyn RelationBackend as RelationBackend>::version" [arg 12] 7,
     call 26 "<str as ToOwned>::to_owned" [arg 27] 8,
     call 29 "<dyn RelationBackend as RelationBackend>::orientation" [arg 12] 9,
     call 28 "<str as ToOwned>::to_owned" [arg 29] 10,
     call 30 "<dyn RelationBackend as RelationBackend>::orientation_selection" [arg 12] 11,
     call 32 "<str as ToOwned>::to_owned" [arg 4] 12
       [assign 23 (.make "BackendInfo" [arg 24, arg 26, arg 28, arg 30])],
     call 33 "<str as ToOwned>::to_owned" [arg 5] 13,
     call 36 "assumptions" [arg 9] 14 [assign 34 (.make "None" []), assign 35 (.make "None" [])],
     call 44 "semantics" [arg 9, arg 12] 15
       [assign 31 (.make "Diagnostic" [arg 32, arg 33, arg 34, arg 35, arg 36]),
        read_ 38 (arg 8 [.field 3]), read_ 39 (arg 8 [.field 4]),
        read_ 40 (arg 9 [.deref, .field 1]), read_ 41 (arg 9 [.deref, .field 2]),
        read_ 42 (arg 9 [.deref, .field 0]), read_ 43 (arg 13),
        assign 37 (.make "Statistics" [arg 6, arg 7, arg 38, arg 39, arg 40, arg 41, arg 42, arg 43])],
     ⟨[assign 0 (.make "Report"
       [.str "1", .str "0.1.2", arg 23, arg 1, arg 2, arg 3, arg 31, arg 37, arg 44])], .drop (loc 8) 16⟩,
     ⟨[], .ret⟩]

def refreshCapture : Capture :=
  ⟨65743, 65762, "fn report::<impl at src/report.rs:73:1: 73:13>::refresh_total(_1: &mut Timings) -> () {",
   Refresh.text⟩

def refreshLayout (image : Array String) : Bool :=
  let declarations := ["    debug self => _1;"] ++
    ([0] ++ List.range' 2 15).filterMap (fun i =>
      (Refresh.localType i).map (fun ty => s!"    let mut _{i}: {ty};")) ++ [""]
  (image.extract refreshCapture.first (refreshCapture.entry - 1)).toList == declarations

def admitted (image : Array String) : Bool :=
  body.check image && ReportHelpers.defaultBody.check image && ReportHelpers.semanticsBody.check image &&
    refreshCapture.check image && Refresh.admitted refreshCapture.text && refreshLayout image

def optionValue (encode : α → Val) : Option α → Val
  | none => .node "None" []
  | some value => .node "Some" [encode value]

def verdictValue (v : MatchCLI.Status) : Val :=
  .node (match v with
    | .yes => "Yes" | .no => "No" | .unknown => "Unknown" | .unsupported => "Unsupported") []

def queryValue : Query → Val
  | .«match» => .node "Match" []

def statusValue (status : MatchReport.Code) : Val :=
  .node (match status with
    | .found => "Found" | .exhausted => "Exhausted" | .limit => "StateLimit"
    | .timeout => "Timeout" | .unsupported => "Unsupported") []

def outcomeValue (o : MatchReport.RawResult) : Val :=
  .node "BackendResult" [statusValue o.code, optionValue .str o.witness, optionValue .str o.relation,
    .nat o.visited, .nat o.generated, .nat o.analysis, .nat o.extraction]

def alphabetValue (ascii : Bool) : Val := .node (if ascii then "Ascii" else "Unicode") []

def configValue (cfg : Settings) : Val :=
  .node "Config" [alphabetValue cfg.ascii, .nat cfg.cap, .nat cfg.timeout, .nat cfg.repeatBound,
    .bool cfg.dotNewline]

def configModel : Val → Option Settings
  | .node "Config" [.node tag [], .nat cap, .nat timeout, .nat repeats, .bool dots] =>
    if tag == "Ascii" then some ⟨true, cap, timeout, repeats, dots⟩
    else if tag == "Unicode" then some ⟨false, cap, timeout, repeats, dots⟩ else none
  | _ => none

theorem configModel_value (cfg : Settings) : configModel (configValue cfg) = some cfg := by
  cases cfg with
  | mk ascii cap timeout repeats dots => cases ascii <;> rfl

private theorem configModel_fields (cfg : Settings) :
    configModel (.node "Config" [.node (if cfg.ascii then "Ascii" else "Unicode") [],
      .nat cfg.cap, .nat cfg.timeout, .nat cfg.repeatBound, .bool cfg.dotNewline]) = some cfg :=
  configModel_value cfg

def backendToken : Val := .node "Backend" []
def scratch : Store := fun _ => .node "Unused" []

def argumentValues (a : Input Backend) (configRef : Val) : List Val :=
  [queryValue a.query, verdictValue a.verdict, optionValue ReportHelpers.encodeWitness a.witness,
    .str a.id, .str a.message, .nat a.leftStates, optionValue .nat a.rightStates, outcomeValue a.outcome,
    configRef, .nat a.parseElapsed, .nat a.buildElapsed, backendToken]

private def frame (s : Store) (config : Val) (inputs : List Val) : Store :=
  (inputs.zipIdx 1).foldl (fun t (v, i) => t.set i v) (s.set 45 config)

def entered (s : Store) (a : Input Backend) : Store :=
  frame s (configValue a.config) (argumentValues a (.ref 45 []))

private def simpleWorld : World := ⟨fun _ => 0, fun _ => none, fun _ _ _ => none⟩

def resolveConfig (s : Store) (v : Val) : Option Settings := do
  let (none, config) ← receiver s v | none
  configModel config

def refreshValue (image : Array String) (timings : Val) : Option Val :=
  if refreshCapture.check image then
    (Refresh.runTyped refreshCapture.text simpleWorld (Refresh.entered scratch timings)).map (· 17)
  else none

/-- Refresh writes the returned timing value through the original caller's path. -/
def world (image : Array String) (r : Runtime) (encodeOpaque : OpaqueValue) : World where
  tagNumber _ := 0
  const _ := none
  call
    | "Duration::as_millis", [a], s => do
      let (none, .nat duration) ← receiver s a | none
      return (.nat duration, s)
    | "<Timings as Default>::default", [], s =>
      (ReportHelpers.defaultBody.invoke image
        (ReportHelpers.defaultWorld (MatchRelA4BaseReport.standardRuntime r)) scratch).map (·, s)
    | "Timings::refresh_total", [.ref root path], s => do
      let timing ← sub (s root) path
      let refreshed ← refreshValue image timing
      let updated ← put refreshed (s root) path
      return (.node "()" [], s.set root updated)
    | "<dyn RelationBackend as RelationBackend>::name", [.node "Backend" []], s =>
      some (.str r.name, s)
    | "<dyn RelationBackend as RelationBackend>::version", [.node "Backend" []], s =>
      some (.str r.version, s)
    | "<dyn RelationBackend as RelationBackend>::orientation", [.node "Backend" []], s =>
      some (.str r.orientation, s)
    | "<dyn RelationBackend as RelationBackend>::orientation_selection", [.node "Backend" []], s =>
      some (encodeOpaque r.selection, s)
    | "<str as ToOwned>::to_owned", [.str value], s => some (.str value, s)
    | "assumptions", [cfg], s => do
      let _ ← resolveConfig s cfg
      return (encodeOpaque r.assumptions, s)
    | "semantics", [cfg, .node "Backend" []], s => do
      let config ← resolveConfig s cfg
      let value ← ReportHelpers.semanticsBody.invoke image (ReportHelpers.semanticsWorld r)
        (ReportHelpers.semanticsInput scratch config)
      return (value, s)
    | "@drop", [.ref _ _, .node "BackendResult" _], s => some (.node "()" [], s)
    | _, _, _ => none

def invoke (image : Array String) (r : Runtime) (encodeOpaque : OpaqueValue) (s : Store) : Option Store :=
  if admitted image then
    (compile body.capture.text).bind fun code => run (world image r encodeOpaque) code code.length 0 s
  else none

/-- Rebase the borrowed configuration in a separate call frame. -/
def enterArgs (caller : Store) : List Val → Option Store
  | [query, verdict, witness, id, message, left, right, outcome, configRef, parse, build, backend] => do
    let (none, config) ← receiver caller configRef | none
    return frame scratch config
      [query, verdict, witness, id, message, left, right, outcome, .ref 45 [], parse, build, backend]
  | _ => none

def invokeArgs (image : Array String) (r : Runtime) (encodeOpaque : OpaqueValue)
    (caller : Store) (args : List Val) : Option Val :=
  (enterArgs caller args).bind fun nested => (invoke image r encodeOpaque nested).map (· 0)

/-- Convert the existing model's full report to the shared value-store layout. -/
def packReport (encodeOpaque : OpaqueValue) : Value → Option Val
  | .row [.text schema, .text tool, .row [.text name, .text version, .text orientation, selection],
      .query q, .status verdict, .witness witness,
      .row [.text ident, .text message, .absent, .absent, assumptions],
      .row [.number left, .rightStates right, .number visited, .number generated,
        .number cap, .number timeout, .flag ascii, timings], semantics] => do
      let t ← ReportHelpers.timingValue timings
      let sem ← ReportHelpers.encodeSemantics semantics
      return .node "Report" [.str schema, .str tool,
        .node "BackendInfo" [.str name, .str version, .str orientation, encodeOpaque selection],
        queryValue q, verdictValue verdict, optionValue ReportHelpers.encodeWitness witness,
        .node "Diagnostic" [.str ident, .str message, .node "None" [], .node "None" [], encodeOpaque assumptions],
        .node "Statistics" [.nat left, optionValue .nat right, .nat visited, .nat generated,
          .nat cap, .nat timeout, alphabetValue ascii, t], sem]
  | _ => none

def encodeRecord (r : Runtime) (encodeOpaque : OpaqueValue) (query : Query)
    (right : Option Nat) (x : MatchReport.Record) : Val :=
  .node "Report" [.str "1", .str "0.1.2",
    .node "BackendInfo" [.str r.name, .str r.version, .str r.orientation, encodeOpaque r.selection],
    queryValue query, verdictValue x.verdict, optionValue ReportHelpers.encodeWitness x.witness,
    .node "Diagnostic" [.str x.id, .str x.detail, optionValue .str x.input, .node "None" [],
      encodeOpaque r.assumptions],
    .node "Statistics" [.nat x.counters.left, optionValue .nat right, .nat x.counters.visited,
      .nat x.counters.generated, .nat x.cfg.cap, .nat x.cfg.timeout, alphabetValue x.cfg.ascii,
      Refresh.timings x.phases.parse x.phases.build x.phases.backend x.phases.extract
        x.phases.validate 0 (.nat x.total)],
    .node "Semantics" [.str "full_string", .str r.witnessOrder, .str "ascii_defined",
      .bool x.cfg.dotNewline, .bool false]]

local notation "TimingsLimit" => (340282366920938463463374607431768211456 : Nat)

def WordInputs (a : Input Backend) : Prop :=
  a.parseElapsed < TimingsLimit ∧ a.buildElapsed < TimingsLimit ∧
    a.outcome.analysis < TimingsLimit ∧ a.outcome.extraction < TimingsLimit

theorem admitted_parts {image : Array String} (ok : admitted image = true) :
    body.check image = true ∧ ReportHelpers.defaultBody.check image = true ∧
    ReportHelpers.semanticsBody.check image = true ∧ refreshCapture.check image = true ∧
    Refresh.admitted Refresh.text = true := by
  simp only [admitted, Bool.and_eq_true, and_assoc, refreshCapture] at ok
  obtain ⟨base, defaults, sem, refresh, typed, _⟩ := ok
  exact ⟨base, defaults, sem, refresh, typed⟩

private def initialTiming (a : Input Backend) : Val :=
  Refresh.timings a.parseElapsed a.buildElapsed a.outcome.analysis a.outcome.extraction 0 0 (.nat 0)

private def finalTiming (a : Input Backend) : Val :=
  Refresh.timings a.parseElapsed a.buildElapsed a.outcome.analysis a.outcome.extraction 0 0
    (.nat (modelBase a).total)

private theorem refresh_exact {image : Array String} (cap : refreshCapture.check image = true)
    (typed : Refresh.admitted Refresh.text = true) (a : Input Backend) (widths : WordInputs a) :
    refreshValue image (initialTiming a) =
      if (modelBase a).total < TimingsLimit then some (finalTiming a) else none := by
  have sameSum : Refresh.total a.parseElapsed a.buildElapsed a.outcome.analysis a.outcome.extraction 0 0 =
      (modelBase a).total := rfl
  have lowering : Refresh.admitted refreshCapture.text = true := typed
  simp only [refreshValue, cap, ite_true, Refresh.runTyped_eq lowering, initialTiming]
  by_cases fits : (modelBase a).total < TimingsLimit
  · have ran := Refresh.exact simpleWorld scratch a.parseElapsed a.buildElapsed a.outcome.analysis
      a.outcome.extraction 0 0 (.nat 0) (by simpa only [sameSum] using fits)
    have seen := congrArg (Option.map Prod.snd) ran
    simpa [Option.map_map, Function.comp_def, fits, finalTiming, sameSum] using seen
  · obtain ⟨parseFit, buildFit, analysisFit, extractFit⟩ := widths
    have ran := Refresh.overflow simpleWorld scratch a.parseElapsed a.buildElapsed a.outcome.analysis
      a.outcome.extraction 0 0 (.nat 0) parseFit buildFit analysisFit extractFit (by decide) (by decide)
      (by simpa only [sameSum] using Nat.le_of_not_gt fits)
    simp [ran, fits]

private theorem default_value {image : Array String} (ok : ReportHelpers.defaultBody.check image = true)
    (r : Runtime) :
    ReportHelpers.defaultBody.invoke image
      (ReportHelpers.defaultWorld (MatchRelA4BaseReport.standardRuntime r)) scratch =
      some (Refresh.timings 0 0 0 0 0 0 (.nat 0)) := by
  rw [ReportHelpers.default_exact ok, MatchRelA4BaseReport.default_timings_exact]
  rfl

private theorem semantics_value {image : Array String}
    (ok : ReportHelpers.semanticsBody.check image = true) (r : Runtime) (cfg : Settings) :
    ReportHelpers.semanticsBody.invoke image (ReportHelpers.semanticsWorld r)
      (ReportHelpers.semanticsInput scratch cfg) =
      some (.node "Semantics" [.str "full_string", .str r.witnessOrder, .str "ascii_defined",
        .bool cfg.dotNewline, .bool false]) := by
  rw [ReportHelpers.semantics_exact ok, MatchRelA4BaseReport.semantics_exact]
  rfl

private theorem storeReadSame (s : Store) (n : Nat) (v : Val) : s.set n v n = v := by
  simp [Store.set]

private theorem storeReadOther (s : Store) (n m : Nat) (v : Val) (other : m ≠ n) :
    s.set n v m = s m := by
  simp [Store.set, other]

private theorem runStep (w : World) (g : List Code) (fuel pc : Nat) (s : Store) (c : Code)
    (found : g[pc]? = some c) (live : c.last ≠ .ret) {result : Option (Nat × Store)}
    (moved : advance w c s = result) :
    run w g (fuel + 1) pc s =
      result.bind fun (next, t) => run w g fuel next t := by
  rw [← moved]
  simp [run, found, live, advance, Option.bind_assoc]

local macro "baseStep" : tactic => `(tactic|
  (rewrite [runStep]
   case found => rfl
   case live => decide
   case moved =>
     simp [advance, body, call, assign, read_, borrow, loc, arg, entered, frame, argumentValues,
       world, resolveConfig, configModel_value, configModel_fields, configValue, alphabetValue, receiver, backendToken, outcomeValue,
       Refresh.timings, assignAll, Rhs.eval, Arg.eval, load, store, locate, walk, sub, put,
       storeReadSame, storeReadOther, End.next, dropArgs, finishDrop, *] <;> rfl
   simp only [Option.bind_none, Option.bind_some, Option.map_none, Option.map_some]))

/-- Match the full report value, including the timings and the released
outcome. Timing overflow prevents a return. -/
theorem exact {image : Array String} (ok : admitted image = true) (r : Runtime) (encodeOpaque : OpaqueValue)
    (a : Input Backend) (s : Store) (widths : WordInputs a) :
    (invoke image r encodeOpaque (entered s a)).map (fun t => (t 0, t 8)) =
      ((runBase pinnedBase r a).bind (packReport encodeOpaque)).map (·, .released) := by
  obtain ⟨bodyOk, defaultOk, semOk, refreshOk, refreshTyped⟩ := admitted_parts ok
  have defaulted := default_value defaultOk r
  have sem := semantics_value semOk r a.config
  have refreshed := refresh_exact refreshOk refreshTyped a widths
  simp only [initialTiming, Refresh.timings] at refreshed defaulted
  have length : body.code.length = 17 := rfl
  simp only [invoke, ok, ite_true, body.compiled bodyOk, Option.bind_some, base_report_exact,
    length, Refresh.limit_eq]
  by_cases fits : (modelBase a).total < TimingsLimit
  · simp only [fits, ite_true]
    iterate 16 baseStep
    simp [body, loc, run, assignAll, Rhs.eval, Arg.eval, load, store, locate, walk,
      sub, put, storeReadSame, storeReadOther, packReport, ReportHelpers.timingValue,
      ReportHelpers.encodeSemantics, expectedReport, MatchRelA4BaseReport.expectedSemantics, timingFields, modelBase, MatchReport.basePhases,
      alphabetValue, configValue, finalTiming, Refresh.timings, Refresh.total, MatchJSON.sum]
  · simp only [fits, ite_false, Option.bind_none, Option.map_none]
    iterate 4 baseStep

theorem invokeArgs_exact {image : Array String} (ok : admitted image = true)
    (r : Runtime) (encodeOpaque : OpaqueValue) (a : Input Backend) (caller : Store) (configRef : Val)
    (configRead : receiver caller configRef = some (none, configValue a.config))
    (widths : WordInputs a) :
    invokeArgs image r encodeOpaque caller (argumentValues a configRef) =
      if (modelBase a).total < TimingsLimit then
        some (encodeRecord r encodeOpaque a.query a.rightStates (modelBase a))
      else none := by
  have read := congrArg (Option.map Prod.fst) (exact ok r encodeOpaque a scratch widths)
  have args : enterArgs caller (argumentValues a configRef) = some (entered scratch a) := by
    simp [enterArgs, argumentValues, entered, configRead]
  simp only [invokeArgs, args, Option.bind_some]
  simp only [Option.map_map, Function.comp_def, Option.map_id_fun', id_eq] at read
  rw [read, base_report_exact, Refresh.limit_eq]
  split <;> rfl

end RegexRel.OneReader.BaseReport
