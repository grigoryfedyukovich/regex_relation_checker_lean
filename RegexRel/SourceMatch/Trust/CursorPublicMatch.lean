module

public import RegexRel.SourceMatch.Trust.ArrayPublicMatch
public import RegexRel.SourceMatch.Trust.PackedStepSafety

/-! The prepared Match worker and witness replay call the same
array-cursor receiver. Acceptance, parser diagnostics, report formatting,
and analyzer return paths reuse the already checked bodies. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CursorPublicMatch

open RustNfaArena (Resources)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire)
open MatchRelC3Seen (Calls)
open MatchRelC3Timed (Fault)
open MatchRelA4Matches (Methods Result)
open MatchRelA4ValidateDecode (Matches)
open PackedArena (Graph)
open PackedPublicMatch (Certificate)
open PublicMatchExecution (Analysis)

def advance {mir : String} (edge : EdgeRoute.Certificate mir) (g : Graph) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) : PackedStepState.Execution :=
  PackedStepState.execute edge.program edge.graph.program (NfaServices.intervalLookup Representatives.canonical.lookup)
    g slots ids.toArray scalar

def methods {mir : String} (edge : EdgeRoute.Certificate mir) (g : Graph) : Methods :=
  ⟨fun _ slots => PackedCursor.close edge.graph.program g slots (.singleton g.entry),
    fun _ slots ids scalar => (advance edge g slots ids scalar).project.result,
    fun _ ids => ArrayPublicMatch.accept edge g ids⟩

theorem advance_exact {mir : String} (edge : EdgeRoute.Certificate mir) (g : Graph) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) :
    (advance edge g slots ids scalar).project = PackedTraversal.advanceTrace edge g slots ids scalar := by
  change (PackedStepState.execute edge.program edge.graph.program
    (GraphRoute.calls edge.graph).contains g slots ids.toArray scalar).project = _
  exact PackedStepState.execute_exact edge g slots ids.toArray scalar

theorem methods_equal {mir : String} (edge : EdgeRoute.Certificate mir) (g : Graph) :
    methods edge g = ArrayPublicMatch.methods edge g := by
  simp only [methods, ArrayPublicMatch.methods, advance_exact, PackedCursor.close_exact,
    PackedTraversal.start]

theorem start_bounded {mir : String} (edge : EdgeRoute.Certificate mir) (g : Graph)
    (slots : Nat) {ids : List Nat} (started : (methods edge g).start ArrayPublicMatch.unused slots = some ids) :
    ∀ id ∈ ids, id < g.rows.size := by
  change (GraphRoute.project (PackedCursor.closeTrace edge.graph.program g slots
    (.singleton g.entry))).result = some ids at started
  cases ran : PackedCursor.closeTrace edge.graph.program g slots (.singleton g.entry) with
  | unsupported => simp [ran, GraphRoute.project, Closure.Path.result] at started
  | fault => simp [ran, GraphRoute.project, Closure.Path.result] at started
  | done trace result =>
    have same : result.ids = ids := by
      simpa [ran, GraphRoute.project, Closure.Path.result] using started
    rw [← same]
    exact PackedCursor.completed_ids_within edge.graph g slots (.singleton g.entry) ran

theorem advance_safe {mir : String} (edge : EdgeRoute.Certificate mir) (g : Graph) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) (closed : ArenaReachability.Closed g)
    (bounded : ∀ id ∈ ids, id < g.rows.size) :
    (advance edge g slots ids scalar).exit.Safe g.rows.size :=
  PackedStepState.execute_safe edge g slots ids.toArray scalar closed.targets
    (fun id member => bounded id (by simpa using member))

theorem advance_bounded {mir : String} (edge : EdgeRoute.Certificate mir) (g : Graph) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) (closed : ArenaReachability.Closed g)
    (bounded : ∀ id ∈ ids, id < g.rows.size) {next : List Nat}
    (advanced : (methods edge g).advance ArrayPublicMatch.unused slots ids scalar = some next) :
    ∀ id ∈ next, id < g.rows.size := by
  have safe := advance_safe edge g slots ids scalar closed bounded
  change (advance edge g slots ids scalar).project.result = some next at advanced
  unfold PackedStepState.Execution.project EdgeRoute.Path.result at advanced
  generalize returned : (advance edge g slots ids scalar).exit = out at safe advanced
  cases out with
  | scanStopped => simp [Except.toOption] at advanced
  | closureStopped => simp [Except.toOption] at advanced
  | returned _ result =>
    have same : result.ids = next := by simpa [Except.toOption] using advanced
    rw [← same]
    exact safe

theorem prepared_advance_safe (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) (width : pattern.utf8ByteSize < 2^64)
    {tree : RustParserRecursive.Parsed} {g : Graph} {drops : List (Nat × Nat)}
    {events : List RecursiveCleanup.Event}
    (ready : ArrayPublicMatch.prepare c rs cfg pattern = some (.ok (tree,g),drops,events))
    (ids : List Nat) (bounded : ∀ id ∈ ids, id < g.rows.size) (scalar : Scalar) :
    let edge := CombinedMatch.stepper c.base.charset.base.decoded.base.prior.base
    (advance edge g rs.stateSlots ids scalar).exit.Safe g.rows.size := by
  exact advance_safe _ g rs.stateSlots ids scalar
    (ArrayPublicMatch.prepared_closed c rs cfg pattern width ready) bounded

def worker {mir : String} (p : MatchExecution.Program) (seen : Calls T)
    (edge : EdgeRoute.Certificate mir) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (g : Graph) (subject : String) : Except Fault (Timed.Output T) :=
  DecodedMatch.worker p seen (methods edge g)
    (Public.invocation rs time.worker cfg ArrayPublicMatch.unused subject)

theorem worker_exact {mir : String} (p : MatchExecution.Program) (seen : Calls T)
    (edge : EdgeRoute.Certificate mir) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (g : Graph) (subject : String) :
    worker p seen edge rs time cfg g subject = ArrayPublicMatch.worker p seen edge rs time cfg g subject := by
  simp only [worker, ArrayPublicMatch.worker, methods_equal]

def replay {mir : String} (p : IterationRoute.Program) (edge : EdgeRoute.Certificate mir)
    (g : Graph) (slots : Nat) (subject : String) : Option Bool :=
  ((ScalarRoute.executeBytes p (methods edge g) ArrayPublicMatch.unused slots subject.toUTF8).result.bind
    Result.observe).map (·.exit.bit)

theorem replay_exact {mir : String} (p : IterationRoute.Program) (edge : EdgeRoute.Certificate mir)
    (g : Graph) (slots : Nat) (subject : String) :
    replay p edge g slots subject = ArrayPublicMatch.replay p edge g slots subject := by
  simp only [replay, ArrayPublicMatch.replay, methods_equal]

def analyze (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (g : Graph) (input : String) : Option Analysis := do
  let route := c.base.charset.base.decoded.base.prior
  let edge := CombinedMatch.stepper route.base
  let cert := route.base.shared.outer.core.exec
  let actual ← (worker cert.program (Seen.calls Public.collisions) edge rs time cfg g input).toOption
  let (draft, replacedInput) ←
    ArrayPublicMatch.draft c.base.diagnostic cfg time.measured g input actual.live.report
  let report := cert.base.report
  let play : Matches := fun _ subject => replay route.iter.program edge g rs.stateSlots subject
  let updated ← MatchCleanup.validateWitness c.base.witness report.report play
    (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString time.measured.validationMs)
    (MatchRelA4ValidateRefine.ofRecord draft) ArrayPublicMatch.unused input
  return ⟨actual, MatchRelA4ValidateRefine.toRecord updated.report, updated.status,
    replacedInput, updated.released⟩

theorem analyze_exact (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (g : Graph) (input : String) :
    analyze c rs time cfg g input = ArrayPublicMatch.analyze c rs time cfg g input := by
  simp only [analyze, ArrayPublicMatch.analyze, worker_exact, replay_exact]

def run (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Option PublicMatchExecution.Result := do
  let (prepared,drops,events) ← ArrayPublicMatch.prepare c rs cfg pattern
  match prepared with
  | .error e =>
    let output ← MatchRoute.finish time cfg pattern input (.error e)
    return ⟨output,drops,events,none⟩
  | .ok (tree,g) =>
    let a ← analyze c rs time cfg g input
    let output ← ArrayPublicMatch.finish c.base.analyzerExit tree g a.report a.validation
    return ⟨output,drops,events,some a⟩

theorem run_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    run c rs time cfg pattern input = ArrayPublicMatch.run c rs time cfg pattern input := by
  simp only [run, ArrayPublicMatch.run, analyze_exact]
  rfl

theorem run_worker (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) {result : PublicMatchExecution.Result}
    {a : Analysis} (returned : run c rs time cfg pattern input = some result)
    (observed : result.analysis = some a) :
    ∃ tree g,
      ArrayPublicMatch.prepare c rs cfg pattern =
        some (.ok (tree,g), result.parserDrops, result.recursiveEvents) ∧
      let route := c.base.charset.base.decoded.base.prior
      worker route.base.shared.outer.core.exec.program (Seen.calls Public.collisions)
        (CombinedMatch.stepper route.base) rs time cfg g input = .ok a.worker := by
  rw [run_exact] at returned
  simpa only [worker_exact] using ArrayPublicMatch.run_worker c rs time cfg pattern input returned observed

def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (run c rs time cfg pattern input).map PublicMatchExecution.Result.output

theorem public_eq (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input := by
  rw [execute, run_exact]
  exact ArrayPublicMatch.public_eq c domain

theorem complete (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  rw [execute, run_exact]
  exact ArrayPublicMatch.complete c domain

end RegexRel.SourceMatch.Trust.CursorPublicMatch
