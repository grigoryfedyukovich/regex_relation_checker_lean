module

public import RegexRel.SourceMatch.Trust.MaterializedLabel
public import RegexRel.SourceMatch.Trust.MeteredLabelMatch

/-! The measured parser produces the tree used to build an arena. Its
prepared transition arrays are shared by the timed Match interpreter and
witness validation. The public result projects to the existing route. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MaterializedMatch

open RustNfaArena (Resources)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelC3Seen (Calls)
open MatchRelC3Timed (Fault)
open MatchRelA4Matches (Methods Result)
open MatchRelA4ValidateDecode (Matches)
open PackedArena (Graph)
open PublicMatchExecution (Analysis)
open MaterializedLabel (Receiver prepare)
open MeteredLabelMatch (Certificate Receipt)

def advance {mir : String} (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) (r : Receiver) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) : PackedStepState.Execution :=
  MaterializedLabel.execute edge.program edge.graph.program label.program r slots ids.toArray scalar

theorem advance_exact {mir : String} (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) (g : Graph) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) :
    advance edge label (prepare g) slots ids scalar = LabelPublicMatch.advance edge label g slots ids scalar := by
  simp only [advance, MaterializedLabel.execute_exact, LabelPublicMatch.advance]

def methods {mir : String} (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) (r : Receiver) : Methods :=
  {LabelPublicMatch.methods edge label r.graph with
    advance := fun _ slots ids scalar => (advance edge label r slots ids scalar).project.result}

theorem methods_exact {mir : String} (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) (g : Graph) :
    methods edge label (prepare g) = LabelPublicMatch.methods edge label g := by
  simp only [methods, show (prepare g).graph = g from rfl, advance_exact, LabelPublicMatch.methods]

def worker {mir : String} (p : MatchExecution.Program) (seen : Calls T)
    (edge : EdgeRoute.Certificate mir) (label : PackedLabel.Certificate mir) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (r : Receiver) (subject : String) : Except Fault (Timed.Output T) :=
  DecodedMatch.worker p seen (methods edge label r)
    (Public.invocation rs time.worker cfg ArrayPublicMatch.unused subject)

theorem worker_exact {mir : String} (p : MatchExecution.Program) (seen : Calls T)
    (edge : EdgeRoute.Certificate mir) (label : PackedLabel.Certificate mir) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (g : Graph) (subject : String) :
    worker p seen edge label rs time cfg (prepare g) subject =
      LabelPublicMatch.worker p seen edge label rs time cfg g subject := by
  simp only [worker, methods_exact, LabelPublicMatch.worker]

def replay {mir : String} (p : IterationRoute.Program) (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) (r : Receiver) (slots : Nat) (subject : String) : Option Bool :=
  ((ScalarRoute.executeBytes p (methods edge label r) ArrayPublicMatch.unused slots subject.toUTF8).result.bind
    Result.observe).map (·.exit.bit)

theorem replay_exact {mir : String} (p : IterationRoute.Program) (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) (g : Graph) (slots : Nat) (subject : String) :
    replay p edge label (prepare g) slots subject = LabelPublicMatch.replay p edge label g slots subject := by
  simp only [replay, methods_exact, LabelPublicMatch.replay]

def validate (c : LabelPublicMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (r : Receiver) (draft : MatchReport.Record) (input : String) := do
  let route := c.base.base.charset.base.decoded.base.prior
  let edge := CombinedMatch.stepper route.base
  let report := route.base.shared.outer.core.exec.base.report
  let play : Matches := fun _ subject => replay route.iter.program edge c.interval r rs.stateSlots subject
  MatchCleanup.validateWitness c.base.base.witness report.report play
    (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString time.measured.validationMs)
    (MatchRelA4ValidateRefine.ofRecord draft) ArrayPublicMatch.unused input

theorem validate_exact (c : LabelPublicMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (g : Graph) (draft : MatchReport.Record) (input : String) :
    validate c rs time (prepare g) draft input = LabelPublicMatch.validate c rs time g draft input := by
  simp only [validate, replay_exact, LabelPublicMatch.validate]

def analyze (c : LabelPublicMatch.Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (r : Receiver) (input : String) : Option Analysis := do
  let route := c.base.base.charset.base.decoded.base.prior
  let edge := CombinedMatch.stepper route.base
  let cert := route.base.shared.outer.core.exec
  let actual ← (worker cert.program (Seen.calls Public.collisions) edge c.interval rs time cfg r input).toOption
  let (draft, replacedInput) ←
    ArrayPublicMatch.draft c.base.base.diagnostic cfg time.measured r.graph input actual.live.report
  let updated ← validate c rs time r draft input
  return ⟨actual, MatchRelA4ValidateRefine.toRecord updated.report, updated.status,
    replacedInput, updated.released⟩

theorem analyze_exact (c : LabelPublicMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (g : Graph) (input : String) :
    analyze c rs time cfg (prepare g) input = LabelPublicMatch.analyze c rs time cfg g input := by
  simp only [analyze, worker_exact, validate_exact, LabelPublicMatch.analyze]
  rfl

def finish (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (pattern input : String) (state : ClassRoute.Ready)
    (parsed : RecursiveCleanup.Run RustParserRecursive.Parsed) : Option PublicMatchExecution.Result := do
  let root := c.parser.base.base.base
  let im := ParserClassAllocation.classImage c.parser.base
  let prepared ← ParserClassTimeline.finish root.parserExit im state parsed.output
  let original ← PublicMatchExecution.parse root.recursive root.parserExit im.base cfg pattern
  match prepared.output with
  | .error e =>
    let output ← MatchRoute.finish time cfg pattern input (.error e)
    return ⟨output,prepared.drops,original.events,none⟩
  | .ok tree =>
    let g ← ArrayPublicMatch.build c.matcher.base rs tree
    let a ← analyze c.matcher rs time cfg (prepare g) input
    let output ← ArrayPublicMatch.finish c.matcher.base.base.analyzerExit tree g a.report a.validation
    return ⟨output,prepared.drops,original.events,some a⟩

theorem finish_exact (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (pattern input : String) (state : ClassRoute.Ready)
    (parsed : RecursiveCleanup.Run RustParserRecursive.Parsed) :
    finish c rs time cfg pattern input state parsed =
      MeteredLabelMatch.finish c rs time cfg pattern input state parsed := by
  simp only [finish, analyze_exact, MeteredLabelMatch.finish]
  rfl

def run (c : Certificate files) (limits : ParserAllocation.Site → Nat) (classBytes : Nat)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (pattern input : String) :
    Option Receipt := do
  if width : pattern.utf8ByteSize < 2^64 then
    let state := MeteredLabelMatch.cursor c pattern width
    let parsed := MeteredLabelMatch.grammar c cfg state
    let trace := MeteredLabelMatch.requests c cfg state classBytes parsed
    let denied := ParserClassTimeline.denied limits classBytes
    match trace.find? denied with
    | some refused => return ⟨.error refused, trace.takeWhile (fun cut => !denied cut)⟩
    | none =>
      let result ← finish c rs time cfg pattern input state parsed
      return ⟨.ok result,trace⟩
  else none

theorem run_exact (c : Certificate files) (limits : ParserAllocation.Site → Nat) (classBytes : Nat)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (pattern input : String) :
    run c limits classBytes rs time cfg pattern input =
      MeteredLabelMatch.run c limits classBytes rs time cfg pattern input := by
  simp only [run, finish_exact, MeteredLabelMatch.run]
  rfl

theorem complete (c : Certificate files) (limits : ParserAllocation.Site → Nat) (classBytes : Nat)
    (domain : Public.Domain rs time cfg pattern input) (width : pattern.utf8ByteSize < 2^64)
    (ok : run c limits classBytes rs time cfg pattern input = some ⟨.ok result,trace⟩) :
    Public.Result files.nfa rs time cfg pattern input (some result.output) := by
  rw [run_exact] at ok
  exact MeteredLabelMatch.complete c limits classBytes domain width ok

theorem returned_worker (c : Certificate files) (limits : ParserAllocation.Site → Nat) (classBytes : Nat)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (pattern input : String)
    (width : pattern.utf8ByteSize < 2^64) {result : PublicMatchExecution.Result}
    {trace : List ParserClassTimeline.Cut} {a : Analysis}
    (returned : run c limits classBytes rs time cfg pattern input = some ⟨.ok result,trace⟩)
    (observed : result.analysis = some a) :
    ∃ tree g,
      ArrayPublicMatch.prepare c.matcher.base rs cfg pattern =
        some (.ok (tree,g), result.parserDrops, result.recursiveEvents) ∧
      RustNfaArena.NfaWF rs g.unpack ∧
      let route := c.matcher.base.base.charset.base.decoded.base.prior
      worker route.base.shared.outer.core.exec.program (Seen.calls Public.collisions)
        (CombinedMatch.stepper route.base) c.matcher.interval rs time cfg (prepare g) input = .ok a.worker := by
  rw [run_exact] at returned
  have ran := ((MeteredLabelMatch.returned c limits classBytes rs time cfg pattern input width).mp returned).1
  obtain ⟨tree,g,ready,worked⟩ := LabelPublicMatch.run_worker c.matcher rs time cfg pattern input ran observed
  refine ⟨tree,g,ready,?_,by simpa only [worker_exact] using worked⟩
  rw [ArrayPublicMatch.prepare_exact] at ready
  exact (PackedPublicMatch.prepared_graph c.matcher.base rs cfg pattern width ready).2.2

end RegexRel.SourceMatch.Trust.MaterializedMatch
