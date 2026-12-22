module

public import RegexRel.SourceRelation.Checked.AnalysisSearch
public import RegexRel.SourceRelation.Checked.TextPreparation
public import RegexRel.SourceRelation.PinnedProcess

/-! Execute canonical relation analysis from the public request, resource
configuration and captured clock observations, then return the measured
report through the selected caller. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CanonicalAnalysis

open RelationModel (Request)
open RustNfaArena (Resources)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaBackend (BackendReport project)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin}

inductive Reached where
  | frontend (error : FrontendFailure)
  | searched (ready : TextPreparation.Ready) (seen : Observed.Run ready.built)

/-- The only data consumed here are the selected text request, configuration,
a native resource service bound and the measured clock events. -/
def start (prep : TextPreparation.Image pg) (route : Route) (cfg : NativeConfig)
    (rs : Resources) (viaCLI : Bool) (x : Request) (events : List Clock.Event) : Option Reached := do
  match ← TextPreparation.run prep route cfg rs viaCLI x with
  | .error error =>
    let selected ← TextEntry.select prep.selection route cfg viaCLI x
    let .frontend returned ← TextEntry.resume prep.selection viaCLI selected (.frontend error) | none
    return .frontend returned
  | .ok ready =>
    let seen ← AnalysisSearch.observe pg.pipeline ready.built cfg.cap.toNat cfg.deadline.toNat events
    return .searched ready seen

inductive Exit where
  | frontend (error : FrontendFailure)
  | returned (ready : TextPreparation.Ready) (seen : Observed.Run ready.built) (exit : ReportContinuation.Exit)

def run (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (route : Route) (cfg : NativeConfig) (rs : Resources) (viaCLI : Bool)
    (header : ByteArray) (args : List String) (x : Request) (events : List Clock.Event) : Option Exit := do
  match ← start prep route cfg rs viaCLI x events with
  | .frontend error => return .frontend error
  | .searched ready seen =>
    let _ ← TextEntry.report prep.selection ready.selection
    let returned ← AnalysisSearch.finish pg.pipeline.base.image bytes viaCLI header args
      ready.selection.request cfg.settings ready.built cfg.cap.toNat seen
    return .returned ready seen returned

theorem frontend_return (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (ctx : Canonical.Context) (viaCLI : Bool) (header : ByteArray) (args : List String) (x : Request)
    (events : List Clock.Event) (width : Observed.InRange x) (pinned : ctx.pin = pin)
    {error : FrontendFailure} (parsed : TextPreparation.readSource ctx.cfg x = .error error) :
    run prep bytes ctx.route ctx.cfg ctx.first viaCLI header args x events = some (.frontend error) := by
  rw [run, start, TextPreparation.run_exact prep ctx viaCLI x width pinned, parsed]
  simp [TextEntry.select_exact _ _ _ _ _ ctx.accepted, TextEntry.resume_exact]

theorem searched_ready (prep : TextPreparation.Image pg) (ctx : Canonical.Context) (viaCLI : Bool)
    (x : Request) {events : List Clock.Event} {ready : TextPreparation.Ready} {seen : Observed.Run ready.built}
    (reached : start prep ctx.route ctx.cfg ctx.first viaCLI x events = some (.searched ready seen)) :
    TextPreparation.run prep ctx.route ctx.cfg ctx.first viaCLI x = some (.ok ready) ∧
      AnalysisSearch.observe pg.pipeline ready.built ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events = some seen := by
  unfold start at reached
  obtain ⟨result, prepared, reached⟩ := Option.bind_eq_some_iff.mp reached
  cases result with
  | error error =>
    obtain ⟨_,_,reached⟩ := Option.bind_eq_some_iff.mp reached
    obtain ⟨returned,_,reached⟩ := Option.bind_eq_some_iff.mp reached
    cases returned <;> simp [pure] at reached
  | ok made =>
    obtain ⟨_, observed, reached⟩ := Option.bind_eq_some_iff.mp reached
    cases reached
    exact ⟨prepared,observed⟩

/-- A sense-preserving tag for the original request. Each alternative
corresponds to a separately selected Rust analysis entry. -/
inductive Command (x : Request) : Type where
  | includes (left right : String) (request : x = .pair .inclusion left right)
  | overlap (left right : String) (request : x = .pair .overlap left right)
  | equivalent (left right : String) (request : x = .pair .equivalence left right)
  | empty (pattern : String) (request : x = .empty pattern)

def command (x : Request) : Command x :=
  match x with
  | .pair .inclusion l r => .includes l r rfl
  | .pair .overlap l r => .overlap l r rfl
  | .pair .equivalence l r => .equivalent l r rfl
  | .empty text => .empty text rfl

structure Result (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (ctx : Canonical.Context) (x : Request) (header : ByteArray) (args : List String)
    (events : List Clock.Event) (ready : TextPreparation.Ready) (seen : Observed.Run ready.built)
    (reply : BackendReport) : Prop where
  route : ctx.route = canonical ∧ ctx.cfg.alphabet = .ascii ∧ 0 < ctx.cfg.cap.toNat
  source : RelationModel.parse ctx.cfg.policy x = .ok ready.input
  graph : RegexAbsenceCertificate.prepare ctx.first ready.input = some ready.built
  measured : AnalysisSearch.Certified pg.pipeline bytes header args x ctx.cfg ready.input ready.built events seen reply
  pinnedFinish : PinnedProcess.finish (Observed.configure ctx seen.timed.trace) ready.built = some (.success reply)
  direct : run prep bytes ctx.route ctx.cfg ctx.first false header args x events =
    some (.returned ⟨TextEntry.expected false x,ready.input,ready.built⟩ seen
      (.direct (.ok (reply,ReportReturn.measuredFields x ctx.cfg.settings ready.built reply seen.timed.trace.phases))))
  caller : run prep bytes ctx.route ctx.cfg ctx.first true header args x events =
    some (.returned ⟨TextEntry.expected true x,ready.input,ready.built⟩ seen
      (.publish reply (ReportReturn.measuredFields x ctx.cfg.settings ready.built reply seen.timed.trace.phases) 99))

/-- A successful execution from the original text and clock service
returns one verdict with the four semantic equivalences in
`Result.measured.original`. Its callers preserve the same bytes and tag. -/
theorem analysis_iff (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (ctx : Canonical.Context) (x : Request) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (events : List Clock.Event) (width : Observed.InRange x) (pinned : ctx.pin = pin)
    {ready : TextPreparation.Ready} {seen : Observed.Run ready.built}
    (reached : start prep ctx.route ctx.cfg ctx.first viaCLI x events = some (.searched ready seen)) :
    ∃ reply, Result prep bytes ctx x header args events ready seen reply := by
  obtain ⟨admitted, observed⟩ := searched_ready prep ctx viaCLI x reached
  obtain ⟨read, built, safe⟩ := TextPreparation.ready_model prep ctx viaCLI x width pinned admitted
  have certified := AnalysisSearch.certified pg.pipeline bytes header args x ctx.cfg ctx.first
    ctx.accepted.2.2 safe read built observed
  have unchanged (other : Bool) := TextPreparation.same_preparation prep ctx viaCLI other x width pinned admitted
  have reaches (other : Bool) :
      start prep ctx.route ctx.cfg ctx.first other x events =
        some (.searched ⟨TextEntry.expected other x,ready.input,ready.built⟩ seen) := by
    rw [start, unchanged]
    simp only [Bind.bind, Option.bind_some, observed, pure]
  have finish : PinnedProcess.finish (Observed.configure ctx seen.timed.trace) ready.built =
      some (.success (project ready.built.profile seen.timed.worker)) := by
    rw [PinnedProcess.finish_exact]
    apply finish_accepted
    rw [certified.model]
    exact analyzePrepared_evaluate ctx.cfg ready.built seen.timed.trace.clock ctx.accepted.2.2
      (Resource.preflight_implies_transition_room ctx.cfg.cap.toNat ready.built safe)
  refine ⟨_,ctx.accepted,read,built,certified,finish,?_,?_⟩
  · rw [run, reaches false]
    simp only [Bind.bind,Option.bind_some,TextEntry.report_exact]
    simp only [TextEntry.expected,certified.direct]
    rfl
  · rw [run, reaches true]
    simp only [Bind.bind,Option.bind_some,TextEntry.report_exact]
    simp only [TextEntry.expected,certified.caller]
    rfl

theorem includes_analysis_iff (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (ctx : Canonical.Context) (l r : String) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (events : List Clock.Event) (width : Observed.InRange (.pair .inclusion l r)) (pinned : ctx.pin = pin)
    {ready : TextPreparation.Ready} {seen : Observed.Run ready.built}
    (reached : start prep ctx.route ctx.cfg ctx.first viaCLI (.pair .inclusion l r) events =
      some (.searched ready seen)) :
    ∃ reply, Result prep bytes ctx (.pair .inclusion l r) header args events ready seen reply :=
  analysis_iff prep bytes ctx _ viaCLI header args events width pinned reached

theorem overlap_analysis_iff (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (ctx : Canonical.Context) (l r : String) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (events : List Clock.Event) (width : Observed.InRange (.pair .overlap l r)) (pinned : ctx.pin = pin)
    {ready : TextPreparation.Ready} {seen : Observed.Run ready.built}
    (reached : start prep ctx.route ctx.cfg ctx.first viaCLI (.pair .overlap l r) events =
      some (.searched ready seen)) :
    ∃ reply, Result prep bytes ctx (.pair .overlap l r) header args events ready seen reply :=
  analysis_iff prep bytes ctx _ viaCLI header args events width pinned reached

theorem equivalent_analysis_iff (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (ctx : Canonical.Context) (l r : String) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (events : List Clock.Event) (width : Observed.InRange (.pair .equivalence l r)) (pinned : ctx.pin = pin)
    {ready : TextPreparation.Ready} {seen : Observed.Run ready.built}
    (reached : start prep ctx.route ctx.cfg ctx.first viaCLI (.pair .equivalence l r) events =
      some (.searched ready seen)) :
    ∃ reply, Result prep bytes ctx (.pair .equivalence l r) header args events ready seen reply :=
  analysis_iff prep bytes ctx _ viaCLI header args events width pinned reached

theorem empty_analysis_iff (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (ctx : Canonical.Context) (pattern : String) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (events : List Clock.Event) (width : Observed.InRange (.empty pattern)) (pinned : ctx.pin = pin)
    {ready : TextPreparation.Ready} {seen : Observed.Run ready.built}
    (reached : start prep ctx.route ctx.cfg ctx.first viaCLI (.empty pattern) events =
      some (.searched ready seen)) :
    ∃ reply, Result prep bytes ctx (.empty pattern) header args events ready seen reply :=
  analysis_iff prep bytes ctx _ viaCLI header args events width pinned reached

/-- Dispatch the tagged original request to its qualified command theorem. -/
theorem canonical_analysis_complete (prep : TextPreparation.Image pg) (bytes : ByteWitness.Image pin.mir pg.cli)
    (ctx : Canonical.Context) (x : Request) (viaCLI : Bool) (header : ByteArray) (args : List String)
    (events : List Clock.Event) (width : Observed.InRange x) (pinned : ctx.pin = pin)
    {ready : TextPreparation.Ready} {seen : Observed.Run ready.built}
    (reached : start prep ctx.route ctx.cfg ctx.first viaCLI x events = some (.searched ready seen)) :
    ∃ reply, Result prep bytes ctx x header args events ready seen reply := by
  cases command x with
  | includes l r h => subst x; exact includes_analysis_iff prep bytes ctx l r viaCLI header args events width pinned reached
  | overlap l r h => subst x; exact overlap_analysis_iff prep bytes ctx l r viaCLI header args events width pinned reached
  | equivalent l r h => subst x; exact equivalent_analysis_iff prep bytes ctx l r viaCLI header args events width pinned reached
  | empty pattern h => subst x; exact empty_analysis_iff prep bytes ctx pattern viaCLI header args events width pinned reached

end RegexRel.SourceRelation.Checked.CanonicalAnalysis
