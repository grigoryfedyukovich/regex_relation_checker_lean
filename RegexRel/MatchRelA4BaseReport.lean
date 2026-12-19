module

public import RegexRel.MatchRelA4BaseReportImage

@[expose] public section
namespace RegexRel.MatchRelA4BaseReport

open MatchRelA4MatchReport (BaseArguments modelBase Image arguments modelCalls executeWitness
  executeWitness_matches_arguments executeWithLeaves executeWithLeaves_exact executeModel)
open MatchReport (RawResult Record)
open MatchJSON (Settings)
open RustNfaArena (Nfa)
open MatchRelA4ReportLeaves (runTiming pinnedTiming timingFields refresh_total_fields_exact Regs)

def standardRuntime (r : Runtime) : Runtime :=
  {r with millis := id, own := id, defaultU128 := 0, dropOutcome := true}

def runDefault (r : Runtime) : Option Value :=
  run pinnedDefault r (extraCall r) []

def runSemantics (r : Runtime) (cfg worker : Value) : Option Value :=
  run pinnedSemantics r (extraCall r) [(1, cfg), (2, worker)]

def baseCalls (r : Runtime) : External
  | regs, .defaultTimings, [] => (runDefault r).map (·, regs)
  | regs, .semantics, [cfg, worker] => (runSemantics r cfg worker).map (·, regs)
  | regs, kind, args => extraCall r regs kind args

def runBase {Backend : Type} (image : List Block) (r : Runtime)
    (a : BaseArguments Settings Nat Backend) : Option Value :=
  let runtime := standardRuntime r
  run image runtime (baseCalls runtime) (inputs a)

def expectedSemantics (r : Runtime) (cfg : Settings) : Value :=
  .row [.text "full_string", .text r.witnessOrder, .text "ascii_defined",
    .flag cfg.dotNewline, .flag false]

def expectedReport {Backend : Type} (r : Runtime) (a : BaseArguments Settings Nat Backend)
    (timings : List Nat) : Value :=
  .row [.text "1", .text "0.1.2",
    .row [.text r.name, .text r.version, .text r.orientation, r.selection],
    .query a.query, .status a.verdict, .witness a.witness,
    .row [.text a.id, .text a.message, .absent, .absent, r.assumptions],
    .row [.number a.leftStates, .rightStates a.rightStates, .number a.outcome.visited,
      .number a.outcome.generated, .number a.config.cap, .number a.config.timeout, .flag a.config.ascii,
      .row (timings.map Value.number)],
    expectedSemantics r a.config]

theorem default_timings_exact (r : Runtime) :
    runDefault r = some (.row (List.replicate 7 (.number r.defaultU128))) := by rfl

theorem semantics_exact (r : Runtime) (cfg : Settings) :
    runSemantics r (configValue cfg) .backend = some (expectedSemantics r cfg) := by rfl

private def beforeTiming : List Nat → List Value := List.map Value.number

private def initialTimes {Backend : Type} (a : BaseArguments Settings Nat Backend) : List Nat :=
  [a.parseElapsed, a.buildElapsed, a.outcome.analysis, a.outcome.extraction, 0, 0, 0]

private def refreshRegisters {Backend : Type} (a : BaseArguments Settings Nat Backend) : Regs Value :=
  List.append [(22, .reference 13), (13, .row (beforeTiming (initialTimes a))),
    (20, .row (List.replicate 7 (.number 0))), (19, .number a.outcome.extraction),
    (18, .number a.outcome.analysis), (16, .number a.buildElapsed), (17, .reference 11),
    (14, .number a.parseElapsed), (15, .reference 10)] (inputs a)

private def refreshResult {Backend : Type} (a : BaseArguments Settings Nat Backend) :
    Option (Value × Regs Value) := do
  let updated ← runTiming pinnedTiming (initialTimes a)
  return (.absent, (13, .row (updated.map Value.number)) :: refreshRegisters a)

private theorem base_at_refresh {Backend : Type} (r : Runtime)
    (a : BaseArguments Settings Nat Backend) :
    runBase pinnedBase r a = (do
      let (value, regs) ← refreshResult a
      eval pinnedBase (standardRuntime r) (baseCalls (standardRuntime r)) 13 4 ((21, value) :: regs)) := by
  rfl

theorem base_report_exact {Backend : Type} (r : Runtime) (a : BaseArguments Settings Nat Backend) :
    runBase pinnedBase r a =
    if (modelBase a).total < 2^128 then
      some (expectedReport r a (timingFields (modelBase a).phases 0 (modelBase a).total))
    else none := by
  let base := modelBase a
  have checked := refresh_total_fields_exact base.phases 0 0
  change runTiming pinnedTiming (initialTimes a) =
      (if base.total < 2^128 then some (timingFields base.phases 0 base.total) else none) at checked
  change _ = if base.total < 2^128 then some (expectedReport r a (timingFields base.phases 0 base.total)) else none
  rw [base_at_refresh, refreshResult, checked]
  split <;> rfl

/-- Runtime values stand for the dynamic dispatch results and assumptions
    vector supplied for this invocation. The duration arguments already
    represent the Rust as_millis observations. The remaining premises model
    successful ownership, default initialization, and result destruction. -/
theorem base_report_runtime_contract {Backend : Type} (r : Runtime)
    (a : BaseArguments Settings Nat Backend)
    (millisExact : r.millis = id) (ownExact : r.own = id)
    (defaultExact : r.defaultU128 = 0) (dropExact : r.dropOutcome = true) :
    run pinnedBase r (baseCalls r) (inputs a) =
    if (modelBase a).total < 2^128 then
      some (expectedReport r a (timingFields (modelBase a).phases 0 (modelBase a).total))
    else none := by
  have same : standardRuntime r = r := by
    cases r
    simp_all [standardRuntime]
  have exact := base_report_exact r a
  unfold runBase at exact
  rw [same] at exact
  exact exact

/-- Publication's Record view retains Match configuration and counters.
    The repeat bound comes from the same supplied config, while the emitted
    statistics and semantics provide the remaining configuration fields. -/
def project (cfg : Settings) : Value → Option Record
  | .row [_, _, _, .query _, .status verdict, .witness evidence,
      .row [.text diagnostic, .text detail, .absent, .absent, _],
      .row [.number left, .rightStates _, .number visited, .number generated,
        .number cap, .number timeout, .flag ascii,
        .row [.number parsing, .number build, .number backend, .number extract,
          .number validation, .number _, .number total]],
      .row [_, _, _, .flag dots, _]] =>
    some ⟨verdict, evidence, diagnostic, detail, none,
      ⟨ascii, cap, timeout, cfg.repeatBound, dots⟩, ⟨left, visited, generated⟩,
      ⟨parsing, build, backend, extract, validation⟩, total⟩
  | _ => none

theorem base_record_exact {Backend : Type} (r : Runtime) (a : BaseArguments Settings Nat Backend) :
    (runBase pinnedBase r a).bind (project a.config) =
      if (modelBase a).total < 2^128 then some (modelBase a) else none := by
  rw [base_report_exact]
  rcases a with ⟨q, v, w, i, m, l, n, outcome, ⟨ascii, cap, timeout, repeats, dots⟩, parse, build, worker⟩
  split <;> rfl

/-- Run the translated Match constructor through the checked witness,
    base report, default timings, semantics, and timing refresh bodies. -/
def executeWithBase {Backend : Type} (image : Image) (runtime : Runtime) (g : Nfa)
    (input : String) (result : RawResult) (cfg : Settings) (parse build : Nat)
    (worker : Backend) : Option Record := do
  let witness ← executeWitness image result
  let a := arguments image modelCalls g result cfg parse build worker
  let report ← (runBase pinnedBase runtime {a with witness}).bind (project cfg)
  return if report.verdict = image.attachOn then {report with input := some input} else report

theorem execute_with_base_exact {Backend : Type} (image : Image) (runtime : Runtime) (g : Nfa)
    (input : String) (result : RawResult) (cfg : Settings) (parse build : Nat) (worker : Backend) :
    executeWithBase image runtime g input result cfg parse build worker =
      executeWithLeaves image g input result cfg parse build worker := by
  let a := arguments image modelCalls g result cfg parse build worker
  let base := modelBase a
  have same : {a with witness := a.witness} = a := by cases a; rfl
  unfold executeWithBase
  rw [executeWitness_matches_arguments image g result cfg parse build worker, executeWithLeaves_exact]
  change (do
    let report ← (runBase pinnedBase runtime {a with witness := a.witness}).bind (project a.config)
    return if report.verdict = image.attachOn then {report with input := some input} else report) =
    executeModel image g input result cfg parse build worker
  rw [same, base_record_exact]
  unfold executeModel MatchRelA4MatchReport.executeProject MatchRelA4MatchReport.execute
  change (if base.total < 2^128 then some base else none).bind
    (fun report => some (if report.verdict = image.attachOn then {report with input := some input} else report)) =
      if (if base.verdict = image.attachOn then {base with input := some input} else base).total < 2^128 then
        some (if base.verdict = image.attachOn then {base with input := some input} else base)
      else none
  by_cases attach : base.verdict = image.attachOn <;> by_cases fits : base.total < 2^128 <;>
    simp only [attach, fits, ite_true, ite_false, Option.bind_some, Option.bind_none]

/-- Connection to the pinned dispatcher before validation. -/
theorem captured_report_with_base_refines {Backend : Type} (runtime : Runtime) (g : Nfa)
    (input : String) (result : RawResult) (cfg : Settings) (parse build : Nat) (worker : Backend) :
    executeWithBase MatchRelA4MatchReport.capturedReport runtime g input result cfg parse build worker =
      if parse + build + result.analysis + result.extraction < 2^128 then
        some (MatchReport.fromOutcome ⟨cfg, g.states.length, parse, build⟩ input result) else none := by
  rw [execute_with_base_exact, MatchRelA4MatchReport.captured_report_with_leaves_refines]

def probeRuntime : Runtime :=
  ⟨id, id, 0, "automata", "0.1.2", "forward", .absent, "shortest", .strings [], true⟩

def probe : BaseArguments Settings Nat Unit :=
  ⟨.match, .no, none, "match.no", "diagnostic", 6, none, ⟨.exhausted, none, none, 7, 8, 9, 10⟩,
    ⟨false, 20, 30, 40, true⟩, 11, 12, ()⟩

def observed (image : List Block) : Option (Nat × Nat × String) :=
  ((runBase image probeRuntime probe).bind (project probe.config)).map
    fun report => (report.counters.visited, report.total, report.detail)

theorem base_report_mutations_distinguished :
    observed pinnedBase = some (7, 42, "diagnostic") ∧
    observed badCounter = some (8, 42, "diagnostic") ∧
    observed badTiming = some (7, 41, "diagnostic") ∧
    observed badDiagnostic = some (7, 42, "match.no") := by
  decide +kernel

end RegexRel.MatchRelA4BaseReport
