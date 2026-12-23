module

public import RegexRel.SourceMatch.Fix04.PublicPinBodies
public import RegexRel.SourceRelation.Checked.CallRoute
public import RegexRel.SourceRelation.Checked.KeyRoute
public import RegexRel.MatchRelA4Assumptions

/-! Selected first-party helpers used to populate successful relation reports.
The report base, semantics, witness constructor, and forward metadata bodies
are bound to the original capture. The assumptions interpreter reads the
config projections, format fragments, and result-array order from MIR.
Trait receiver identity is supplied by the admitted forward Automata route.
Library formatting, storage and duration operations use their contracts. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.AuxRoute

open SourceMatch
open MatchJSON (Settings Phases)
open MatchRelA4BaseReport
open MatchRelA4ReportLeaves (runWitness pinnedWitness standardWitnessCalls witnessNew)
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Read the operands between exact pieces of a selected MIR instruction.
The selected strings are printable ASCII and contain no escape sequences. -/
def between (text before after : String) : Option String := do
  let ["", tail] := text.splitOn before | none
  let [value, ""] := tail.splitOn after | none
  return value

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else none

/-- A length-prefixed ASCII fragment of rustc's fmt argument byte string.
This only decodes the literal fragment grammar used by assumptions. -/
def fragment (text : String) : Option String := do
  let '\\' :: 'x' :: a :: b :: chars := text.toList | none
  let size := 16 * (← hexDigit a) + (← hexDigit b)
  guard (chars.length == size)
  guard (chars.all fun c => decide (32 ≤ c.toNat ∧ c.toNat < 127) && c != '\\' && c != '"')
  return String.ofList chars

def formatParts (text : String) : Option (String × String) := do
  let [first, last] := text.splitOn r"\xc0" | none
  let [suffixText, ""] := last.splitOn r"\x00" | none
  let trailing ← if suffixText.isEmpty then some "" else fragment suffixText
  return (← fragment first, trailing)

structure AssumptionFormat where
  field : Nat
  before : String
  after : String
  deriving DecidableEq, Repr

structure Assumptions where
  first : String
  formats : List AssumptionFormat
  order : List Nat
  deriving DecidableEq, Repr

/-- Each site pairs a typed config borrow with a format literal instruction.
Full block binding also checks the format trait and the intermediate
register assignments that lead to the output array. -/
def formatSites : List (Nat × String × Nat × String) := [
  (76742, "        _12 = &((*_1).§: config::Alphabet);", 76750, "15"),
  (76773, "        _21 = &((*_1).§: usize);", 76781, "24"),
  (76795, "        _30 = &((*_1).§: u64);", 76803, "33"),
  (76817, "        _39 = &((*_1).§: usize);", 76825, "42"),
  (76839, "        _48 = &((*_1).§: bool);", 76847, "51")
]

def readFormat (ls : Array String) (site : Nat × String × Nat × String) :
    Option AssumptionFormat := do
  let (atField, pattern, atFormat, reg) := site
  let [field] ← CallRoute.lines ls [(atField, pattern)] | none
  let text ← ls[atFormat - 1]?
  let bytes ← between text ("        _" ++ reg ++ " = const b\"") "\";"
  let (left, right) ← formatParts bytes
  return ⟨field, left, right⟩

def readAssumptions (ls : Array String) : Option Assumptions := do
  let first ← ls[76737 - 1]? >>= fun line => between line "        _4 = const \"" "\";"
  let formats ← formatSites.mapM (readFormat ls)
  let order ← CallRoute.lines ls [(76889,
    "        (((*_58).1: std::mem::ManuallyDrop<[std::string::String; 6]>).0: [std::string::String; 6]) = [move _§, move _§, move _§, move _§, move _§, move _§];")]
  return ⟨first, formats, order⟩

def assumptionCode (p : Assumptions) : Option (List AssumptionLine) :=
  let slots : List (Nat × AssumptionLine) := [(3, .fixed p.first)] ++
    ([5, 17, 26, 35, 44].zip (p.formats.map fun x => .formats x.field x.before x.after))
  p.order.mapM fun slot => (slots.find? (·.1 == slot)).map Prod.snd

def expectedAssumptions : Assumptions :=
  ⟨"regexes use full-string matching semantics", [
    ⟨0, "alphabet mode is ", ""⟩, ⟨1, "NFA and product-state limit is ", ""⟩,
    ⟨2, "timeout is ", " ms"⟩, ⟨3, "max_repeat is ", ""⟩,
    ⟨4, "dot_matches_newline is ", ""⟩], [3, 5, 17, 26, 35, 44]⟩

theorem expected_formats : assumptionCode expectedAssumptions = some pinnedAssumptions := rfl

structure BackendCode where
  name : String
  version : String
  orientation : String
  witnessOrder : String
  deriving DecidableEq, Repr

def leaf (ls : Array String) (line : Nat) : Option String := do
  between (← ls[line - 1]?) "        _0 = const \"" "\";"

def readBackend (ls : Array String) : Option BackendCode :=
  return ⟨← leaf ls 7020, ← leaf ls 7035, ← leaf ls 6490, ← leaf ls 6514⟩

def expectedBackend : BackendCode :=
  ⟨"in_process_automata", "0.1.2", "forward", "shortest_codepoint_length_then_lowest_scalar_value"⟩

/-- Diagnostic tuple positions in the two outcome-to-report continuations.
The complete branch wiring is checked by CallRoute on the composed route. -/
def diagnosticSites : List Nat :=
  [15764, 15771, 15778, 15798, 15465, 15472, 15560, 15532, 15567, 15526, 15553, 15538]

def readDiagnostic (ls : Array String) (line : Nat) : Option (String × String) := do
  let raw ← ls[line - 1]?
  let [_, pair, last] := raw.splitOn ", const \"" | none
  let [code, ""] := pair.splitOn "\"" | none
  let [message, _] := last.splitOn "\"," | none
  return (code, message)

def expectedDiagnostics : List (String × String) := [
  ("RR_TIMEOUT", "analysis reached the configured timeout"),
  ("RR_STATE_LIMIT", "analysis reached the configured state limit"),
  ("RR_EMPTY", "the language is empty"),
  ("RR_EMPTY_WITNESS", "the language is not empty"),
  ("RR_TIMEOUT", "analysis reached the configured timeout"),
  ("RR_STATE_LIMIT", "analysis reached the configured product-state limit"),
  ("RR_INCLUDED", "the left language is included in the right language"),
  ("RR_INCLUDE_COUNTEREXAMPLE", "the left language is not included in the right language"),
  ("RR_OVERLAP_EMPTY", "the two languages are disjoint"),
  ("RR_OVERLAP_NONEMPTY", "the two languages overlap"),
  ("RR_EQUIVALENT", "the two languages are equivalent"),
  ("RR_EQUIV_COUNTEREXAMPLE", "the two languages are not equivalent")
]

structure Program where
  settings : Assumptions
  backend : BackendCode
  diagnostic : List (String × String)
  deriving DecidableEq, Repr

def canonical : Program := ⟨expectedAssumptions, expectedBackend, expectedDiagnostics⟩

def candidate (mir : String) : Option Program := do
  let ls := (Artifact.rows mir).toArray
  return ⟨← readAssumptions ls, ← readBackend ls, ← diagnosticSites.mapM (readDiagnostic ls)⟩

/-- Includes both wrapper forwarding bodies and the actual supplied
metadata methods. The wrapper constructor initializes its selection cell to
None. Forward never updates it. The relation callers are admitted separately. -/
def bodies : List PublicPin.Body :=
  [PublicPin.pin6485, PublicPin.pin6509, PublicPin.pin7015, PublicPin.pin7030,
   PublicPin.pin7247, PublicPin.pin8599, PublicPin.pin8614, PublicPin.pin8629,
   PublicPin.pin8672, PublicPin.pin8703, PublicPin.pin15872, Fix04.PublicPin.pinBodies[37]'(by decide),
   PublicPin.pin16448, PublicPin.pin64521, PublicPin.pin65289, PublicPin.pin65743]

/-- The outcome switches and constructor calls supplement the selected
tuple reads. The wrappers, ownership moves and cleanup use CallRoute. -/
def reportSites : List (Nat × String) := [
  (15378, r#"fn report_from_binary_outcome(_1: Query, _2: &Nfa, _3: &Nfa, _4: BackendResult, _5: &Config, _6: Duration, _7: Duration, _8: &dyn RelationBackend) -> report::Report {"#),
  (15448, r#"        switchInt(move _14) -> [0: bb6, 1: bb5, 2: bb4, 3: bb3, 4: bb2, otherwise: bb1];"#),
  (15478, r#"        switchInt(move _34) -> [0: bb19, 1: bb22, 2: bb21, 3: bb20, 4: bb19, otherwise: bb1];"#),
  (15502, r#"        switchInt(move _22) -> [0: bb11, 1: bb14, 2: bb13, 3: bb12, 4: bb11, otherwise: bb1];"#),
  (15591, r#"        _0 = base_report(copy _1, copy _9, copy _12, copy _10, copy _11, move _49, move _51, copy _4, copy _5, copy _6, copy _7, copy _8) -> [return: bb27, unwind unreachable];"#),
  (15706, r#"fn report_from_empty_outcome(_1: &Nfa, _2: BackendResult, _3: &Config, _4: Duration, _5: Duration, _6: &dyn RelationBackend) -> report::Report {"#),
  (15747, r#"        switchInt(move _12) -> [0: bb6, 1: bb5, 2: bb4, 3: bb3, 4: bb2, otherwise: bb1];"#),
  (15814, r#"        _0 = base_report(move _27, copy _7, copy _10, copy _8, copy _9, move _28, move _30, copy _2, copy _3, copy _4, copy _5, copy _6) -> [return: bb12, unwind unreachable];"#)]

def bound (mir : String) : Bool :=
  let ls := Artifact.rows mir
  let image := ls.toArray
  bodies.all (·.check ls) && reportSites.all (fun (line, expected) =>
    image[line - 1]? == some expected)

def decode (mir : String) : Option Program := do
  let p ← candidate mir
  if p = canonical ∧ bound mir = true then some p else none

theorem decode_iff {mir : String} {p : Program} :
    decode mir = some p ↔ candidate mir = some p ∧ p = canonical ∧ bound mir = true := by
  unfold decode
  cases h : candidate mir with
  | none => simp
  | some c =>
    change (if c = canonical ∧ bound mir = true then some c else none) = some p ↔
      some c = some p ∧ p = canonical ∧ bound mir = true
    by_cases ok : c = canonical ∧ bound mir = true
    · simp only [ite_eq_left ok, Option.some.injEq]
      exact ⟨fun e => ⟨e,e.symm.trans ok.1,ok.2⟩, And.left⟩
    · rw [ite_eq_right ok]
      constructor
      · intro h
        cases h
      · rintro ⟨e,pass⟩
        cases e
        exact False.elim (ok pass)

theorem body_bound {mir : String} {p : Program} (ok : decode mir = some p)
    {b : PublicPin.Body} (mem : b ∈ bodies) : PublicPin.Bound b (Artifact.rows mir) := by
  have checks := (Bool.and_eq_true_iff.mp (decode_iff.mp ok).2.2).1
  exact PublicPin.Body.check_iff.mp ((List.all_eq_true.mp checks) b mem)

def assumptions (p : Program) (cfg : Settings) : Option (List String) := do
  let code ← assumptionCode p.settings
  return runAssumptions code cfg

theorem assumptions_exact {mir : String} {p : Program} (ok : decode mir = some p) (cfg : Settings) :
    assumptions p cfg = some (assumptionStrings cfg) := by
  rw [(decode_iff.mp ok).2.1]
  change (some (runAssumptions pinnedAssumptions cfg) : Option (List String)) = _
  rw [pinned_assumptions_exact]

def formatRuntime (p : Program) (cfg : Settings) : Option Runtime := do
  let text ← assumptions p cfg
  return ⟨id, id, 0, p.backend.name, p.backend.version, p.backend.orientation, .absent,
    p.backend.witnessOrder, .strings text, true⟩

theorem runtime_exact {mir : String} {p : Program} (ok : decode mir = some p) (cfg : Settings) :
    formatRuntime p cfg = some (invocationRuntime cfg .automata .forward) := by
  unfold formatRuntime
  rw [assumptions_exact ok]
  rw [(decode_iff.mp ok).2.1]
  rfl

def relationText (out : BackendReport) : String :=
  (out.relation.map Rendering.tagName).getD "counterexample"

def witness (out : BackendReport) : Option (Option MatchReport.Evidence) :=
  match out.witness with
  | none => some none
  | some value => (runWitness pinnedWitness standardWitnessCalls value (relationText out)).map some

theorem witness_exact (out : BackendReport) :
    witness out = some (out.witness.map (fun value => witnessNew value (relationText out))) := by
  cases h : out.witness <;> simp [witness, h, MatchRelA4ReportLeaves.witness_new_exact]

/-! The shared base interpreter is query-parametric at the register level.
Its supplied query value is copied into the output record, so relation
reports pass the actual query name there. The remaining arguments below
are the relation outcome and its original prepared graph sizes. -/

def status (out : BackendReport) : MatchCLI.Status :=
  match out.verdict with
  | some true => .yes
  | some false => .no
  | none => .unknown

def outcome (out : BackendReport) (times : Phases) : MatchReport.RawResult :=
  ⟨match out.status with
    | .decided => if out.witness.isSome then .found else .exhausted
    | .stateLimit => .limit
    | .timeout => .timeout,
    out.witness, out.relation.map Rendering.tagName, out.nodes, out.transitions,
    times.backend, times.extract⟩

def arguments (reason : String × String) (cfg : Settings) (b : Prepared) (out : BackendReport)
    (times : Phases) (proof : Option MatchReport.Evidence) :
    MatchRelA4MatchReport.BaseArguments Settings Nat Unit :=
  let sizes := Rendering.sizes b
  ⟨.match, status out, proof, reason.1, reason.2, sizes.1, sizes.2, outcome out times, cfg,
    times.parse, times.build, ()⟩

/-- Replace the otherwise unused Match token in the shared base evaluator's
input frame. The projector below consumes the query emitted by the MIR. -/
def queryInputs (a : MatchRelA4MatchReport.BaseArguments Settings Nat Unit) (x : Request) :
    MatchRelA4ReportLeaves.Regs Value :=
  (1, Value.text (Rendering.name x)) :: (inputs a).drop 1

def runBase (r : Runtime) (a : MatchRelA4MatchReport.BaseArguments Settings Nat Unit)
    (x : Request) : Option Value :=
  let runtime := standardRuntime r
  MatchRelA4BaseReport.run pinnedBase runtime (baseCalls runtime) (queryInputs a x)

abbrev BaseArguments := MatchRelA4MatchReport.BaseArguments Settings Nat Unit

structure ReportFields where
  schema : String
  tool : String
  backend : BackendCode
  query : String
  verdict : MatchCLI.Status
  witness : Option MatchReport.Evidence
  diagnostic : String × String
  assumptions : List String
  counts : Nat × Option Nat × Nat × Nat
  limits : Nat × Nat × Bool
  baseTimings : List Nat
  semantics : String × String × Bool × Bool
  deriving DecidableEq, Repr

/-- Times here are the base-stage values. Validation and rendering timing
writes remain in the existing clock and validation interpreters. -/
def project : Value → Option ReportFields
  | .row [.text schema, .text tool, .row [.text name, .text version, .text dir, .absent],
    .text query, .status verdict, .witness w,
    .row [.text code, .text msg, .absent, .absent, .strings extra],
    .row [.number left, .rightStates right, .number visits, .number moves,
      .number cap, .number timeout, .flag ascii, .row timings],
    .row [.text mode, .text order, .text classes, .flag dots, .flag bounded]] => do
      let values ← phasesFromFields timings
      return ⟨schema, tool, ⟨name, version, dir, order⟩, query, verdict, w,
        (code,msg), extra, (left,right,visits,moves), (cap,timeout,ascii), values, (mode,classes,dots,bounded)⟩
  | _ => none

def diagnosticIndex (x : Request) (out : BackendReport) : Nat :=
  let present := out.witness.isSome.toNat
  match x, out.status with
  | .empty _, .timeout => 0
  | .empty _, .stateLimit => 1
  | .empty _, .decided => 2 + present
  | .pair .., .timeout => 4
  | .pair .., .stateLimit => 5
  | .pair .inclusion .., .decided => 6 + present
  | .pair .overlap .., .decided => 8 + present
  | .pair .equivalence .., .decided => 10 + present

def diagnostic (p : Program) (x : Request) (out : BackendReport) : Option (String × String) :=
  p.diagnostic[diagnosticIndex x out]?

theorem diagnostic_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (x : Request) (out : BackendReport) :
    diagnostic p x out = some (Rendering.diagnostic x out) := by
  rw [(decode_iff.mp ok).2.1]
  obtain ⟨stop, verdict, word, relation, nodes, moves⟩ := out
  cases x with
  | empty => cases stop <;> cases word <;> rfl
  | pair kind => cases stop <;> cases kind <;> cases word <;> rfl

def report (p : Program) (x : Request) (cfg : Settings) (b : Prepared)
    (out : BackendReport) (times : Phases) : Option ReportFields := do
  let runtime ← formatRuntime p cfg
  let proof ← witness out
  let reason ← diagnostic p x out
  let value ← runBase runtime (arguments reason cfg b out times proof) x
  project value

open MatchRelA4ReportLeaves (runTiming pinnedTiming timingFields refresh_total_fields_exact)
open MatchRelA4MatchReport (modelBase)

def initialTimes (a : BaseArguments) : List Nat :=
  timingFields (modelBase a).phases 0 0

/-- Live base-report registers immediately before the timing refresh. -/
def refreshRegs (a : BaseArguments) (x : Request) : MatchRelA4ReportLeaves.Regs Value :=
  List.append [(22, .reference 13), (13, .row ((initialTimes a).map Value.number)),
    (20, .row (List.replicate 7 (.number 0))), (19, .number a.outcome.extraction),
    (18, .number a.outcome.analysis), (16, .number a.buildElapsed), (17, .reference 11),
    (14, .number a.parseElapsed), (15, .reference 10)] (queryInputs a x)

theorem base_at_refresh (r : Runtime) (a : BaseArguments) (x : Request) :
    runBase r a x = (do
      let (value, regs) ← (do
        let times ← runTiming pinnedTiming (initialTimes a)
        return (Value.absent, (13, Value.row (times.map Value.number)) :: refreshRegs a x))
      eval pinnedBase (standardRuntime r) (baseCalls (standardRuntime r)) 13 4 ((21, value) :: regs)) := by
  rfl

def baseTotal (times : Phases) : Nat :=
  times.parse + times.build + times.backend + times.extract

theorem base_fits {times : Phases} {rendering : Nat}
    (fits : MatchJSON.Fits128 times rendering) : baseTotal times < 2^128 := by
  unfold MatchJSON.Fits128 MatchJSON.sum at fits
  unfold baseTotal
  omega

def model (x : Request) (cfg : Settings) (b : Prepared) (out : BackendReport)
    (times : Phases) : ReportFields :=
  let sizes := Rendering.sizes b
  ⟨"1", "0.1.2", expectedBackend, Rendering.name x, status out,
    out.witness.map (fun v => witnessNew v (relationText out)), Rendering.diagnostic x out,
    assumptionStrings cfg, (sizes.1,sizes.2,out.nodes,out.transitions), (cfg.cap,cfg.timeout,cfg.ascii),
    timingFields {times with validate := 0} 0 (baseTotal times),
    ("full_string","ascii_defined",cfg.dotNewline,false)⟩

/-- The projected fields are determined by the checked configuration,
the original graphs, the worker report and its observed times. The reader
computes the timing total and diagnostic from those inputs. -/
theorem report_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (x : Request) (cfg : Settings) (b : Prepared) (out : BackendReport) (times : Phases) :
    report p x cfg b out times = if baseTotal times < 2^128 then some (model x cfg b out times) else none := by
  unfold report
  rw [runtime_exact ok, witness_exact, diagnostic_exact ok]
  simp only [Bind.bind, Option.bind_some]
  let proof := out.witness.map (fun value => witnessNew value (relationText out))
  let a := arguments (Rendering.diagnostic x out) cfg b out times proof
  have total : (modelBase a).total = baseTotal times := by simp [modelBase, a, arguments,
    baseTotal, outcome, MatchJSON.sum, MatchReport.basePhases]
  have refreshed := refresh_total_fields_exact (modelBase a).phases 0 0
  change runTiming pinnedTiming (initialTimes a) =
      (if (modelBase a).total < 2^128 then
        some (timingFields (modelBase a).phases 0 (modelBase a).total) else none) at refreshed
  change (runBase (invocationRuntime cfg .automata .forward) a x).bind project = _
  rw [base_at_refresh, refreshed, total]
  split
  · rfl
  · rfl

theorem assumptions_json {mir : String} {p : Program} (ok : decode mir = some p) (cfg : Settings) :
    (assumptions p cfg).map (fun xs => assumptionsJsonView (xs.map String.toList)) =
      some (MatchJSON.assumptions.emit cfg) := by
  rw [assumptions_exact ok, Option.map_some, assumption_strings_json_exact]

/-- A prepared relation runs through the collision-tolerant key services
and the validator before the checked report base reads its final fields. -/
def finish {mir : String} {σ : Type} [BEq σ] (p : Program) (keys : KeyRoute.Program)
    (route : Pipeline.Program mir) (digest : KeyRoute.Feed → σ)
    (x : Request) (cfg : Settings) (b : Prepared) (times : Phases)
    (clock : RustSearchExpand.ObservationSupply) : Option (BackendReport × ReportFields) := do
  let found ← KeyRoute.workers keys route digest b.query b.profile cfg.cap cfg.timeout clock
  let .ok out ← WitnessReplay.validateRun route.validator b cfg.cap found | none
  let fields ← report p x cfg b out times
  return (out, fields)

theorem finish_exact {mir : String} {σ : Type} [BEq σ] [LawfulBEq σ]
    {p : Program} {keys : KeyRoute.Program}
    (metadata : decode mir = some p) (keyed : KeyRoute.decode mir = some keys)
    (route : Pipeline.Program mir) (digest : KeyRoute.Feed → σ)
    (x : Request) (cfg : Settings) (b : Prepared) (times : Phases)
    (clock : RustSearchExpand.ObservationSupply) :
    finish p keys route digest x cfg b times clock = (do
      let found ← Pipeline.workers route b.query b.profile cfg.cap cfg.timeout clock
      let .ok out ← WitnessReplay.validateRun route.validator b cfg.cap found | none
      if baseTotal times < 2^128 then some (out, model x cfg b out times) else none) := by
  unfold finish
  rw [KeyRoute.workers_agree keyed]
  cases h : Pipeline.workers route b.query b.profile cfg.cap cfg.timeout clock with
  | none => rfl
  | some worker =>
    simp only [Bind.bind, Option.bind_some]
    cases h : WitnessReplay.validateRun route.validator b cfg.cap worker with
    | none => rfl
    | some checked =>
      cases checked with
      | error => rfl
      | ok out =>
        simp only [Option.bind_some, report_exact metadata]
        split <;> rfl

/-- Reuse the exact input and timings of a qualified direct/CLI call. The
report-field projection only runs after that call returns success. -/
def observe (p : Program) (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (calls : CallRoute.Program) (viaCLI : Bool) (x : Request) :
    Option (BackendReport × ReportFields) := do
  let (_, b) ← SourceMatch.Trust.Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first x
  let .success out ← if viaCLI then CallRoute.analyze ctx pg calls x else CallRoute.direct ctx pg calls x
    | none
  let fields ← report p x ctx.cfg.settings b out ctx.options.phases
  return (out, fields)

theorem observe_qualified {p : Program} {ctx : Canonical.Context} {pg : CommandTrace.Program ctx.pin}
    {calls : CallRoute.Program} {x : Request} {q : RegexScalarCodec.QueryInput} {b : Prepared}
    {out : BackendReport} {meaning : Prop} (ok : decode ctx.pin.mir = some p)
    (qualified : CallRoute.Qualified ctx pg calls x q b out meaning)
    (fits : baseTotal ctx.options.phases < 2^128) (viaCLI : Bool) :
    observe p ctx pg calls viaCLI x = some (out, model x ctx.cfg.settings b out ctx.options.phases) := by
  have fields := report_exact ok x ctx.cfg.settings b out ctx.options.phases
  rw [ite_eq_left fits] at fields
  cases viaCLI <;> simp [observe, qualified.source, qualified.cliCall, qualified.directCall, fields]

/-- The accepted clock trace supplies the width bound for these base
fields. Its validation and rendering times are observed separately. -/
theorem observe_clock_qualified {p : Program} {ctx : Canonical.Context}
    {pg : CommandTrace.Program ctx.pin} {trace : Clock.Trace}
    {calls : CallRoute.Program} {x : Request} {q : RegexScalarCodec.QueryInput} {b : Prepared}
    {out : BackendReport} {meaning : Prop} (ok : decode ctx.pin.mir = some p)
    (valid : trace.valid = true)
    (qualified : CallRoute.Qualified (Observed.configure ctx trace) pg calls x q b out meaning)
    (viaCLI : Bool) :
    observe p (Observed.configure ctx trace) pg calls viaCLI x =
      some (out, model x ctx.cfg.settings b out trace.phases) :=
  observe_qualified (ctx := Observed.configure ctx trace) ok qualified
    (base_fits (Clock.valid_clock trace valid).2) viaCLI

end RegexRel.SourceRelation.Checked.AuxRoute
