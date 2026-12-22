module

public import RegexRel.SourceMatch.Trust.CursorPublicMatch
public import RegexRel.SourceMatch.Trust.PackedLabel
public import RegexRel.SourceMatch.Trust.PackedAccept
public import RegexRel.MatchRelD2MirCharsetBounds

/-! Bind the captured interval lookup to the graph used by the timed Match
worker and independent witness replay. A successful checked compilation
supplies the word bounds for every stored label read. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LabelPublicMatch

open RustNfaArena (Resources)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire)
open MatchRelC3Seen (Calls)
open MatchRelC3Timed (Fault)
open MatchRelA4Matches (Methods Result)
open MatchRelA4ValidateDecode (Matches)
open PackedArena (Graph)
open MatchRelA1MirCaptured (captured)
open PublicMatchExecution (Analysis)

abbrev ImageText (c : PackedPublicMatch.Certificate files) :=
  PublicMatchExecution.ImageText c.base.charset

structure Certificate (files : PublicPin.Files) where
  base : PackedPublicMatch.Certificate files
  interval : PackedLabel.Certificate (ImageText base)

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← PackedPublicMatch.certify files
  let interval ← PackedLabel.certify (ImageText base)
  return ⟨base,interval⟩

theorem stored_label {rs : Resources} {g : Graph}
    (wf : RustNfaArena.NfaWF rs g.unpack) {i : Nat} {row : Build.Row}
    (read : g.rows[i]? = some row) {edge : RustNfaArena.Transition}
    (member : edge ∈ row.transitions) :
    RustNfaArena.labelAdmitted edge.label = true := by
  have inGraph : Build.unpackRow row ∈ g.unpack.states := by
    apply List.mem_map.mpr
    exact ⟨row, Array.mem_toList_iff.mpr (Array.mem_of_getElem? read), rfl⟩
  exact wf.labels (Build.unpackRow row) inGraph edge (by simpa [Build.unpackRow] using member)

theorem prepared_label (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) (width : pattern.utf8ByteSize < 2^64)
    {tree : RustParserRecursive.Parsed} {g : Graph} {drops : List (Nat × Nat)}
    {events : List RecursiveCleanup.Event}
    (ready : ArrayPublicMatch.prepare c.base rs cfg pattern = some (.ok (tree,g),drops,events))
    {i : Nat} {row : Build.Row} (read : g.rows[i]? = some row)
    {edge : RustNfaArena.Transition} (member : edge ∈ row.transitions) :
    edge.label.val.toArray.size ≤ 0x110000 ∧
      (∀ interval ∈ edge.label.val.toArray, interval.lo ≤ interval.hi ∧ interval.hi < 2^32) := by
  rw [ArrayPublicMatch.prepare_exact] at ready
  have wf := (PackedPublicMatch.prepared_graph c.base rs cfg pattern width ready).2.2
  obtain ⟨count, endpoints⟩ := MatchRelD2MirFromExpr.admitted_label_width edge.label (stored_label wf read member)
  refine ⟨by simpa using count, ?_⟩
  intro interval present
  have h := endpoints interval (by simpa using present)
  exact ⟨h.1, h.2.trans_lt (by decide)⟩

theorem prepared_probes (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) (width : pattern.utf8ByteSize < 2^64)
    {tree : RustParserRecursive.Parsed} {g : Graph} {drops : List (Nat × Nat)}
    {events : List RecursiveCleanup.Event}
    (ready : ArrayPublicMatch.prepare c.base rs cfg pattern = some (.ok (tree,g),drops,events))
    {i : Nat} {row : Build.Row} (read : g.rows[i]? = some row)
    {edge : RustNfaArena.Transition} (member : edge ∈ row.transitions) (ch : Scalar) :
    let items := edge.label.val.toArray
    let probe := PackedLabel.probe captured items ch.val
    PackedLabel.search probe items.size =
      (Partition.machine (fun i => probe i.toNat) items.size.toUInt64).map PackedLabel.Search.ofWord ∧
    ∃ r, PackedLabel.run c.interval.program items ch = some r ∧
      r.caller.2 = .ok (RustIntervals.test edge.label.val ch) ∧
      (∀ e ∈ r.probes, PackedLabel.ValidRead probe items.size e) ∧ r.probes.length ≤ 22 := by
  have bound := (prepared_label c rs cfg pattern width ready read member).1
  have room : edge.label.val.toArray.size < 2^64 := bound.trans_lt (by decide)
  have budget : edge.label.val.length ≤ 2^21 := by
    rw [List.size_toArray] at bound
    exact bound.trans (by decide)
  obtain ⟨r, ran, caller, probes, count⟩ := PackedLabel.run_exact edge.label ch
  refine ⟨PackedLabel.search_word _ _ room, r, ?_, ?_, ?_, ?_⟩
  · simpa only [c.interval.exactProgram] using ran
  · rw [caller]
    exact Representatives.contains_exact edge.label ch
  · simpa only [List.size_toArray] using probes
  · rw [count]
    exact (Partition.comparison_budget _ 21).mpr budget

def advance {mir : String} (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) (g : Graph) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) : PackedStepState.Execution :=
  PackedStepState.execute edge.program edge.graph.program (PackedLabel.contains label.program)
    g slots ids.toArray scalar

theorem advance_exact {mir : String} (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) (g : Graph) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) :
    advance edge label g slots ids scalar = CursorPublicMatch.advance edge g slots ids scalar := by
  have calls : PackedLabel.contains label.program =
      NfaServices.intervalLookup Representatives.canonical.lookup := by
    rw [label.exactProgram]
    funext set letter
    rw [PackedLabel.contains_exact]
    change (Execution.runBody captured set.val letter).toOption =
      (match Execution.runBody captured set.val letter with
        | .ok bit => some bit
        | .error _ => none)
    cases Execution.runBody captured set.val letter <;> rfl
  rw [advance, CursorPublicMatch.advance, calls]

def methods {mir : String} (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) (g : Graph) : Methods :=
  {CursorPublicMatch.methods edge g with
    advance := fun _ slots ids scalar => (advance edge label g slots ids scalar).project.result
    accept := fun _ ids => PackedAccept.accept edge g ids}

theorem methods_exact {mir : String} (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) (g : Graph) :
    methods edge label g = CursorPublicMatch.methods edge g := by
  simp only [methods, advance_exact, PackedAccept.accept_exact]
  rfl

def worker {mir : String} (p : MatchExecution.Program) (seen : Calls T)
    (edge : EdgeRoute.Certificate mir) (label : PackedLabel.Certificate mir) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (g : Graph) (subject : String) : Except Fault (Timed.Output T) :=
  DecodedMatch.worker p seen (methods edge label g)
    (Public.invocation rs time.worker cfg ArrayPublicMatch.unused subject)

theorem worker_exact {mir : String} (p : MatchExecution.Program) (seen : Calls T)
    (edge : EdgeRoute.Certificate mir) (label : PackedLabel.Certificate mir) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (g : Graph) (subject : String) :
    worker p seen edge label rs time cfg g subject = CursorPublicMatch.worker p seen edge rs time cfg g subject := by
  simp only [worker, CursorPublicMatch.worker, methods_exact]

def replay {mir : String} (p : IterationRoute.Program) (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) (g : Graph) (slots : Nat) (subject : String) : Option Bool :=
  ((ScalarRoute.executeBytes p (methods edge label g) ArrayPublicMatch.unused slots subject.toUTF8).result.bind
    Result.observe).map (·.exit.bit)

theorem replay_exact {mir : String} (p : IterationRoute.Program) (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) (g : Graph) (slots : Nat) (subject : String) :
    replay p edge label g slots subject = CursorPublicMatch.replay p edge g slots subject := by
  simp only [replay, CursorPublicMatch.replay, methods_exact]

def validate (c : Certificate files) (rs : Resources) (time : Public.Time)
    (g : Graph) (draft : MatchReport.Record) (input : String) := do
  let route := c.base.base.charset.base.decoded.base.prior
  let edge := CombinedMatch.stepper route.base
  let report := route.base.shared.outer.core.exec.base.report
  let play : Matches := fun _ subject => replay route.iter.program edge c.interval g rs.stateSlots subject
  MatchCleanup.validateWitness c.base.base.witness report.report play
    (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString time.measured.validationMs)
    (MatchRelA4ValidateRefine.ofRecord draft) ArrayPublicMatch.unused input

def analyze (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (g : Graph) (input : String) : Option Analysis := do
  let route := c.base.base.charset.base.decoded.base.prior
  let edge := CombinedMatch.stepper route.base
  let cert := route.base.shared.outer.core.exec
  let actual ← (worker cert.program (Seen.calls Public.collisions) edge c.interval rs time cfg g input).toOption
  let (draft, replacedInput) ←
    ArrayPublicMatch.draft c.base.base.diagnostic cfg time.measured g input actual.live.report
  let updated ← validate c rs time g draft input
  return ⟨actual, MatchRelA4ValidateRefine.toRecord updated.report, updated.status,
    replacedInput, updated.released⟩

theorem analyze_exact (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (g : Graph) (input : String) :
    analyze c rs time cfg g input = CursorPublicMatch.analyze c.base rs time cfg g input := by
  simp only [analyze, CursorPublicMatch.analyze, worker_exact, validate, replay_exact]

def run (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Option PublicMatchExecution.Result := do
  let (prepared,drops,events) ← ArrayPublicMatch.prepare c.base rs cfg pattern
  match prepared with
  | .error e =>
    let output ← MatchRoute.finish time cfg pattern input (.error e)
    return ⟨output,drops,events,none⟩
  | .ok (tree,g) =>
    let a ← analyze c rs time cfg g input
    let output ← ArrayPublicMatch.finish c.base.base.analyzerExit tree g a.report a.validation
    return ⟨output,drops,events,some a⟩

theorem run_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    run c rs time cfg pattern input = CursorPublicMatch.run c.base rs time cfg pattern input := by
  simp only [run, CursorPublicMatch.run, analyze_exact]
  rfl

theorem run_worker (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) {result : PublicMatchExecution.Result}
    {a : Analysis} (returned : run c rs time cfg pattern input = some result)
    (observed : result.analysis = some a) :
    ∃ tree g,
      ArrayPublicMatch.prepare c.base rs cfg pattern =
        some (.ok (tree,g), result.parserDrops, result.recursiveEvents) ∧
      let route := c.base.base.charset.base.decoded.base.prior
      worker route.base.shared.outer.core.exec.program (Seen.calls Public.collisions)
        (CombinedMatch.stepper route.base) c.interval rs time cfg g input = .ok a.worker := by
  rw [run_exact] at returned
  simpa only [worker_exact] using CursorPublicMatch.run_worker c.base rs time cfg pattern input returned observed

def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (run c rs time cfg pattern input).map PublicMatchExecution.Result.output

theorem public_eq (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input := by
  rw [execute, run_exact]
  exact CursorPublicMatch.public_eq c.base domain

theorem complete (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  rw [execute, run_exact]
  exact CursorPublicMatch.complete c.base domain

end RegexRel.SourceMatch.Trust.LabelPublicMatch
