module

public import RegexRel.SourceMatch.Trust.PackedPublicMatch
public import RegexRel.SourceMatch.Trust.ArenaReachability

/-! The public worker, witness replay, report and cleanup share the same
packed receiver. The existing worker and iteration interpreters receive
an empty compatibility argument. Their three captured calls close over the
published arrays and endpoints. The report reads the row count from the
array header, and analyzer cleanup releases the packed value. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ArrayPublicMatch

open RustNfaArena (Nfa Resources)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire Out)
open MatchRelC3Seen (Calls LiveRunning)
open MatchRelC3Timed (Invocation Fault BackendResult)
open MatchRelA4Matches (Methods Result)
open MatchRelA4ValidateDecode (Matches Error)
open MatchJSON (Measured)
open RustParserRecursive (Parsed)
open PackedArena (Graph)
open PackedPublicMatch (Certificate)
open PublicMatchExecution (Analysis)

/-- This argument keeps the original interpreter type. No graph operation
consults its fields. -/
def unused : Nfa := ⟨[],0,0⟩

/-- The acceptance body reads only the accept field of its receiver. -/
def accept {mir : String} (c : EdgeRoute.Certificate mir) (g : Graph) (ids : List Nat) :
    Option Bool :=
  Accepting.method c.graph.methods.accept ⟨[],0,g.exit⟩ ids

def methods {mir : String} (c : EdgeRoute.Certificate mir) (g : Graph) : Methods :=
  ⟨fun _ slots => PackedTraversal.start c g slots,
   fun _ slots ids scalar => (PackedTraversal.advanceTrace c g slots ids scalar).result,
   fun _ ids => accept c g ids⟩

structure Agreement (m n : Methods) (g h : Nfa) : Prop where
  start : ∀ slots, m.start g slots = n.start h slots
  advance : ∀ slots ids scalar, m.advance g slots ids scalar = n.advance h slots ids scalar
  accept : ∀ ids, m.accept g ids = n.accept h ids

theorem methods_agree {mir : String} (c : EdgeRoute.Certificate mir) (g : Graph) (arg : Nfa) :
    Agreement (methods c g) (EdgeRoute.methods c) arg g.unpack := by
  have packed := PackedTraversal.methods_agree c g
  exact ⟨packed.start, packed.advance, fun _ => rfl⟩

variable {T : Type}

private theorem eof_agreement (seen : Calls T)
    {m n : Methods} (x : Invocation) (h : Nfa) (agree : Agreement m n x.graph h)
    (offset : Nat) (live : LiveRunning T) :
    Timed.eof seen m x offset live = Timed.eof seen n {x with graph := h} offset live := by
  unfold Timed.eof
  dsimp only
  rw [agree.accept]

private theorem attempt_agreement (seen : Calls T)
    {m n : Methods} (x : Invocation) (h : Nfa) (agree : Agreement m n x.graph h)
    (offset : Nat) (live : LiveRunning T) (ch : Scalar)
    (resume : LiveRunning T → Except Fault (Timed.Output T)) :
    Timed.attempt seen m x offset live ch resume =
      Timed.attempt seen n {x with graph := h} offset live ch resume := by
  unfold Timed.attempt
  dsimp only
  rw [agree.advance]
  by_cases late : MatchSource.nanos x.samples live.reads ≥ MatchSource.asNanos x.deadlineMs
  · rw [ite_eq_left late, ite_eq_left late]
    rfl
  · rw [ite_eq_right late, ite_eq_right late]
    cases overflow : (Timed.addOne live.generated).2 with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases n.advance h x.slots live.subset ch <;> rfl

private theorem drive_agreement (seen : Calls T)
    {m n : Methods} (x : Invocation) (h : Nfa) (agree : Agreement m n x.graph h)
    (fuel offset : Nat) (live : LiveRunning T) :
    Timed.drive seen m x fuel offset live =
      Timed.drive seen n {x with graph := h} fuel offset live := by
  induction fuel generalizing offset live with
  | zero => rfl
  | succ fuel ih =>
    simp only [Timed.drive]
    cases Subject.read x.subject.toByteArray offset with
    | none => rfl
    | some item =>
      cases item with
      | none => exact eof_agreement seen x h agree offset live
      | some pair =>
        rcases pair with ⟨ch, after⟩
        have next : Timed.drive seen m x fuel after =
            Timed.drive seen n {x with graph := h} fuel after := funext (ih after)
        exact (congrArg (Timed.attempt seen m x after live ch) next).trans
          (attempt_agreement seen x h agree after live ch _)

theorem worker_agreement {rows : List String} {p : MatchExecution.Program}
    (decoded : MatchExecution.decode rows = some p) (seen : Calls T)
    {m n : Methods} (x : Invocation) (h : Nfa) (agree : Agreement m n x.graph h) :
    DecodedMatch.worker p seen m x = DecodedMatch.worker p seen n {x with graph := h} := by
  simp only [DecodedMatch.worker_exact, MatchExecution.execute_exact decoded, Timed.run]
  rw [show n.start ({x with graph := h} : Invocation).graph x.slots = n.start h x.slots from rfl,
    agree.start]
  cases n.start h x.slots with
  | none => rfl
  | some ids => exact drive_agreement seen x h agree _ _ _

private theorem loop_agreement (p : IterationRoute.Program)
    {m n : Methods} {g h : Nfa} (agree : Agreement m n g h) (slots : Nat) (bytes : ByteArray)
    (fuel offset visits : Nat) (ids : List Nat) :
    ScalarRoute.loop p m g slots bytes fuel offset visits ids =
      ScalarRoute.loop p n h slots bytes fuel offset visits ids := by
  induction fuel generalizing offset visits ids with
  | zero => rfl
  | succ fuel ih =>
    simp only [ScalarRoute.loop, agree.advance, IterationRoute.acceptExit, agree.accept, ih]

theorem replay_agreement (p : IterationRoute.Program)
    {m n : Methods} {g h : Nfa} (agree : Agreement m n g h) (slots : Nat) (bytes : ByteArray) :
    ScalarRoute.executeBytes p m g slots bytes = ScalarRoute.executeBytes p n h slots bytes := by
  simp only [ScalarRoute.executeBytes, agree.start, loop_agreement p agree]

def worker {mir : String} (p : MatchExecution.Program) (seen : Calls T)
    (edge : EdgeRoute.Certificate mir) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (g : Graph) (subject : String) : Except Fault (Timed.Output T) :=
  DecodedMatch.worker p seen (methods edge g) (Public.invocation rs time.worker cfg unused subject)

theorem worker_exact {mir : String} {rows : List String} {p : MatchExecution.Program}
    (decoded : MatchExecution.decode rows = some p) (seen : Calls T)
    (edge : EdgeRoute.Certificate mir) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (g : Graph) (subject : String) :
    worker p seen edge rs time cfg g subject =
      DecodedMatch.worker p seen (EdgeRoute.methods edge)
        (Public.invocation rs time.worker cfg g.unpack subject) :=
  worker_agreement decoded seen _ g.unpack (methods_agree edge g unused)

def replay {mir : String} (p : IterationRoute.Program) (edge : EdgeRoute.Certificate mir)
    (g : Graph) (slots : Nat) (subject : String) : Option Bool :=
  ((ScalarRoute.executeBytes p (methods edge g) unused slots subject.toUTF8).result.bind
    Result.observe).map (·.exit.bit)

theorem replay_exact {mir : String} (p : IterationRoute.Program) (edge : EdgeRoute.Certificate mir)
    (g : Graph) (slots : Nat) (subject : String) :
    replay p edge g slots subject =
      ((ScalarRoute.executeBytes p (EdgeRoute.methods edge) g.unpack slots subject.toUTF8).result.bind
        Result.observe).map (·.exit.bit) := by
  unfold replay
  rw [replay_agreement p (methods_agree edge g unused)]

def reportCalls {Backend : Type} :
    MatchRelA4MatchReport.Calls Graph MatchJSON.Settings Nat Backend MatchReport.Record :=
  ⟨fun g => g.rows.size, MatchRelA4MatchReport.modelWitness, MatchRelA4MatchReport.modelBase,
    MatchReport.Record.verdict, fun x input => {x with input := some input}⟩

def draft (p : PublicMatchOwnership.Program) (cfg : NativeConfig) (time : Measured) (g : Graph)
    (subject : String) (backend : BackendResult) : Option (MatchReport.Record × List (Option String)) := do
  let image := MatchRelA4MatchReport.capturedReport
  let runtime := MatchRelA4BaseReport.invocationRuntime cfg.settings .automata .forward
  let worker := MatchRelG3ApiEntry.defaultBackend
  let witness ← MatchRelA4MatchReport.executeWitness image backend.raw
  let args := MatchRelA4MatchReport.arguments image reportCalls g
    backend.raw cfg.settings time.parsingMs time.buildMs worker
  let base ← (MatchRelA4BaseReport.runBase MatchRelA4BaseReport.pinnedBase runtime
    {args with witness}).bind (MatchRelA4BaseReport.project cfg.settings)
  PublicMatchOwnership.attach p subject base

theorem draft_exact (p : PublicMatchOwnership.Program) (cfg : NativeConfig) (time : Measured) (g : Graph)
    (subject : String) (backend : BackendResult) :
    draft p cfg time g subject backend = PublicMatchOwnership.draft p cfg time g.unpack subject backend := by
  have size : g.unpack.states.length = g.rows.size := by simp [Graph.unpack]
  unfold draft PublicMatchOwnership.draft MatchRelA4MatchReport.arguments
  simp only [reportCalls, MatchRelA4MatchReport.modelCalls, size]

def finish (p : MatchCleanup.Program) (tree : Parsed) (g : Graph) (report : MatchReport.Record)
    (validation : Except Error Unit) : Wire :=
  MatchCleanup.cleanup p ⟨some tree,some g,some (.inl report : Out),[]⟩
    (validation.mapError MatchRelG3Lift.internal)

theorem finish_exact (c : Certificate files) (tree : Parsed) (g : Graph) (report : MatchReport.Record)
    (validation : Except Error Unit) :
    finish c.base.analyzerExit tree g report validation =
      MatchCleanup.finish c.base.analyzerExit tree g.unpack report validation := by
  rw [(MatchCleanup.admitted c.base.analyzerChecked).2]
  cases validation with
  | ok u => cases u; rfl
  | error err => rfl

def analyze (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (g : Graph) (input : String) : Option Analysis := do
  let route := c.base.charset.base.decoded.base.prior
  let edge := CombinedMatch.stepper route.base
  let cert := route.base.shared.outer.core.exec
  let actual ← (worker cert.program (Seen.calls Public.collisions) edge rs time cfg g input).toOption
  let (draft, replacedInput) ← draft c.base.diagnostic cfg time.measured g input actual.live.report
  let report := cert.base.report
  let play : Matches := fun _ subject => replay route.iter.program edge g rs.stateSlots subject
  let updated ← MatchCleanup.validateWitness c.base.witness report.report play
    (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString time.measured.validationMs)
    (MatchRelA4ValidateRefine.ofRecord draft) unused input
  return ⟨actual, MatchRelA4ValidateRefine.toRecord updated.report, updated.status,
    replacedInput, updated.released⟩

theorem analyze_exact (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (g : Graph) (input : String) :
    analyze c rs time cfg g input = PackedPublicMatch.analyze c rs time cfg g input := by
  unfold analyze PackedPublicMatch.analyze
  dsimp only
  simp only [worker_exact (c.base.charset.base.decoded.base.prior.base.shared.outer.core.exec.decoded),
    draft_exact, PackedPublicMatch.bound_methods_exact, MatchCleanup.validateWitness]
  simp only [replay_exact, Public.invocation]

def build (c : Certificate files) (rs : Resources) (tree : Parsed) : Option Graph :=
  ArenaReachability.fromExpr (PackedPublicMatch.ofPublic c.base c.epsilon)
    rs (RustParserAnchors.eraseAnchors tree.expr)

theorem build_exact (c : Certificate files) (rs : Resources) (tree : Parsed) :
    build c rs tree = PackedPublicMatch.build c rs tree := by
  rw [build, PackedPublicMatch.build, PackedPublicMatch.public_program c.base c.checked,
    ArenaReachability.from_expr_exact]

def prepare (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    Option (PackedPublicMatch.Prepared × List (Nat × Nat) × List RecursiveCleanup.Event) := do
  let parsed ← PublicMatchExecution.parse c.base.recursive c.base.parserExit
    (PublicMatchExecution.parser c.base) cfg pattern
  match parsed.result.output with
  | .error e => return (.error e, parsed.result.drops, parsed.events)
  | .ok tree =>
    let graph ← build c rs tree
    return (.ok (tree,graph),parsed.result.drops,parsed.events)

theorem prepare_exact (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    prepare c rs cfg pattern = PackedPublicMatch.prepare c rs cfg pattern := by
  simp only [prepare, PackedPublicMatch.prepare, build_exact]
  rfl

theorem prepared_closed (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) (width : pattern.utf8ByteSize < 2^64)
    {tree : Parsed} {g : Graph} {drops : List (Nat × Nat)} {events : List RecursiveCleanup.Event}
    (returned : prepare c rs cfg pattern = some (.ok (tree,g),drops,events)) :
    ArenaReachability.Closed g := by
  rw [prepare_exact] at returned
  exact ArenaReachability.unpack_closed (PackedPublicMatch.prepared_graph c rs cfg pattern width returned).2.2

def run (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Option PublicMatchExecution.Result := do
  let (prepared,drops,events) ← prepare c rs cfg pattern
  match prepared with
  | .error e =>
    let output ← MatchRoute.finish time cfg pattern input (.error e)
    return ⟨output,drops,events,none⟩
  | .ok (tree,g) =>
    let a ← analyze c rs time cfg g input
    let output ← finish c.base.analyzerExit tree g a.report a.validation
    return ⟨output,drops,events,some a⟩

theorem run_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    run c rs time cfg pattern input = PackedPublicMatch.run c rs time cfg pattern input := by
  simp only [run, PackedPublicMatch.run, prepare_exact, analyze_exact, finish_exact]
  rfl

theorem analysis_worker (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (g : Graph) (input : String) {a : Analysis}
    (ran : analyze c rs time cfg g input = some a) :
    let route := c.base.charset.base.decoded.base.prior
    worker route.base.shared.outer.core.exec.program (Seen.calls Public.collisions)
      (CombinedMatch.stepper route.base) rs time cfg g input = .ok a.worker := by
  dsimp only
  simp only [analyze, Bind.bind] at ran
  obtain ⟨actual, called, made⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨draftReport, released⟩, _, validated⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨updated, _, returned⟩ := Option.bind_eq_some_iff.mp validated
  cases returned
  let route := c.base.charset.base.decoded.base.prior
  generalize worker route.base.shared.outer.core.exec.program (Seen.calls Public.collisions)
    (CombinedMatch.stepper route.base) rs time cfg g input = result at called ⊢
  cases result <;> simp_all [Except.toOption]

/-- A returned report with an analysis observation comes from the worker
borrowing the very array receiver published by the checked builder. -/
theorem run_worker (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) {result : PublicMatchExecution.Result}
    {a : Analysis} (returned : run c rs time cfg pattern input = some result)
    (observed : result.analysis = some a) :
    ∃ tree g,
      prepare c rs cfg pattern = some (.ok (tree,g), result.parserDrops, result.recursiveEvents) ∧
      let route := c.base.charset.base.decoded.base.prior
      worker route.base.shared.outer.core.exec.program (Seen.calls Public.collisions)
        (CombinedMatch.stepper route.base) rs time cfg g input = .ok a.worker := by
  unfold run at returned
  obtain ⟨⟨prepared,drops,events⟩, published, finished⟩ := Option.bind_eq_some_iff.mp returned
  cases prepared with
  | error diagnostic =>
    obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp finished
    cases same
    cases observed
  | ok pair =>
    obtain ⟨tree, g⟩ := pair
    obtain ⟨a', analyzed, closed⟩ := Option.bind_eq_some_iff.mp finished
    obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp closed
    cases same
    cases observed
    exact ⟨tree,g,published,analysis_worker c rs time cfg g input analyzed⟩

def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (run c rs time cfg pattern input).map PublicMatchExecution.Result.output

theorem public_eq (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input := by
  rw [execute, run_exact]
  exact PackedPublicMatch.public_eq c domain

theorem complete (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  rw [execute, run_exact, PackedPublicMatch.run_exact]
  exact PublicMatchExecution.complete c.base domain

end RegexRel.SourceMatch.Trust.ArrayPublicMatch
