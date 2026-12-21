module

public import RegexRel.SourceRelation.Checked.CheckedExecution
public import RegexRel.SourceMatch.Trust.ScalarRoute
public import RegexRel.SourceMatch.Trust.ShorthandRoute

/-! Canonical forward Match with the checked shorthand constructors and
byte-backed validation on the original subject. The two services run on
the same admitted library image as the parser, compiler and worker. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.DecodedMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire)
open RustNfaArena (Resources)
open RustParserAnchors (eraseAnchors)

structure Certificate (files : PublicPin.Files) where
  base : ConstructorMatch.Certificate files
  shorthand : ShorthandRoute.Image base.prior.base.shared.outer.core.exec.base.report.text

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← ConstructorMatch.certify files
  return ⟨base, ← ShorthandRoute.attach base.escapes⟩

variable {files : PublicPin.Files}

/-- Keep the combined parser cursor in scope for both shorthand and
ordinary tokens, including literals and range endpoints. -/
def parser (c : Certificate files) :
    ShorthandRoute.Image c.base.prior.base.shared.outer.core.exec.base.report.text :=
  {c.shorthand with esc :=
    {c.base.escapes with cls :=
      {c.base.prior.classes with cursor := CombinedMatch.parser c.base.prior.base}}}

def prepare (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) : Option MatchPipeline.Prepared := do
  match ← ShorthandRoute.parse (parser c) cfg pattern with
  | .error e => return .error e
  | .ok tree =>
    let g ← ConstructorRoute.fromExpr c.base.nodes c.base.prior.base.shared.compiler
      c.base.prior.base.shared.outer.core.exec.base.compiler Build.witness rs (eraseAnchors tree.expr)
    return .ok (tree,g)

theorem prepare_exact (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) :
    prepare c rs cfg pattern = ConstructorMatch.prepare c.base rs cfg pattern := by
  simp only [prepare, ConstructorMatch.prepare, ShorthandRoute.substitute]
  rfl

open MatchRelA4Matches (Methods)
open MatchRelC3Seen (Calls LiveRunning)
open MatchRelC3Timed (Fault Invocation)
open RustParserStream (currentOffset)
open RustPublicParsedMatch (sourceWord)
open Timed (Output)

variable {T : Type}

/-- The timed worker shares the scalar service with validation. The worker
keeps its own timed stop and previously decoded ownership continuations. -/
def drive (p : MatchExecution.Program) (seen : Calls T) (m : Methods) (x : Invocation) :
    Nat → Nat → LiveRunning T → Except Fault (Output T)
  | 0, _, _ => .error .callFailed
  | fuel + 1, offset, state =>
    match ScalarRoute.read x.subject.toUTF8 offset with
    | none => .error .callFailed
    | some none =>
      if MatchExecution.nextSite p false = 13 then
        MatchExecution.finish p seen m x offset state
      else .error .callFailed
    | some (some (ch, after)) =>
      if MatchExecution.nextSite p true = 12 then
        MatchExecution.attempt p seen m x after state ch (drive p seen m x fuel after)
      else .error .callFailed

theorem drive_exact (p : MatchExecution.Program) (seen : Calls T) (m : Methods) (x : Invocation)
    (word : List Scalar) (i fuel oldFuel : Nat) (state : LiveRunning T)
    (remaining : (sourceWord x.subject).drop i = word)
    (room : word.length < fuel) (oldRoom : word.length < oldFuel) :
    drive p seen m x fuel (currentOffset x.subject i) state =
      MatchExecution.drive p seen m x oldFuel (currentOffset x.subject i) state := by
  induction word generalizing i fuel oldFuel state with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases oldFuel with
      | zero => omega
      | succ oldFuel =>
        rw [drive, MatchExecution.drive, ScalarRoute.read_exact, String.toUTF8_eq_toByteArray,
          Subject.read_nil remaining]
  | cons ch tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases oldFuel with
      | zero => omega
      | succ oldFuel =>
        have later : (sourceWord x.subject).drop (i + 1) = tail := by
          rw [← List.drop_drop, remaining]
          rfl
        have nextRoom : tail.length < fuel := by simpa using room
        have nextOldRoom : tail.length < oldFuel := by simpa using oldRoom
        have rest : drive p seen m x fuel (currentOffset x.subject (i + 1)) =
            MatchExecution.drive p seen m x oldFuel (currentOffset x.subject (i + 1)) :=
          funext (fun next => ih (i + 1) fuel oldFuel next later nextRoom nextOldRoom)
        rw [drive, MatchExecution.drive, ScalarRoute.read_exact, String.toUTF8_eq_toByteArray,
          Subject.read_cons remaining]
        change (if _ then MatchExecution.attempt p seen m x _ _ _
          (drive p seen m x fuel (currentOffset x.subject (i + 1))) else _) = _
        rw [rest]

def worker (p : MatchExecution.Program) (seen : Calls T) (m : Methods) (x : Invocation) :
    Except Fault (Output T) :=
  match m.start x.graph x.slots with
  | none => .error .callFailed
  | some initial =>
    let owned := seen.cloneKey initial
    let table := (seen.insert seen.new owned).2
    drive p seen m x (x.subject.toUTF8.size + 1) 0 ⟨initial,table,0,p.seed,0⟩

theorem worker_exact (p : MatchExecution.Program) (seen : Calls T) (m : Methods) (x : Invocation) :
    worker p seen m x = MatchExecution.execute p seen m x := by
  rw [worker, MatchExecution.execute]
  cases m.start x.graph x.slots with
  | none => rfl
  | some initial =>
    have room : (sourceWord x.subject).length < x.subject.toUTF8.size + 1 := by
      change (RustSearchWitness.decode x.subject).length < x.subject.toUTF8.size + 1
      simpa using Nat.lt_succ_of_le (MatchRelA3Counters.scalar_count_le_utf8_bytes x.subject)
    have oldRoom : (sourceWord x.subject).length < x.subject.length + 1 := by
      rw [MatchSubjectIdentity.source_length]
      omega
    let state : LiveRunning T := ⟨initial,(seen.insert seen.new (seen.cloneKey initial)).2,0,p.seed,0⟩
    have ran := drive_exact p seen m x (sourceWord x.subject) 0 _ _ state
      List.drop_zero room oldRoom
    simpa only [(MatchRelA3ValidatorCalls.chars_start x.subject).1] using ran

def analyzePrepared (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : RustNfaArena.Nfa) (input : String) : Option MatchPipeline.Analyzed := do
  let methods := EdgeRoute.methods (CombinedMatch.stepper c.base.prior.base)
  let cert := c.base.prior.base.shared.outer.core.exec
  let x := Public.invocation rs time.worker cfg graph input
  let actual ← (worker cert.program (Seen.calls Public.collisions) methods x).toOption
  let validation : Option (MatchReport.Record × Except MatchRelA4ValidateDecode.Error Unit) := do
    let draft ← Report.draft cfg time.measured graph input actual.live.report
    let report := cert.base.report
    let iterator := {c.base.prior.iter with edges := CombinedMatch.stepper c.base.prior.base}
    (decodedValidation report.report (ScalarRoute.replay iterator x.slots)
      (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString time.measured.validationMs)
      (MatchRelA4ValidateRefine.ofRecord draft) graph input).map
        (fun updated => (MatchRelA4ValidateRefine.toRecord updated.1, updated.2))
  validation.map Except.ok

theorem analyze_prepared_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : RustNfaArena.Nfa) (input : String) :
    analyzePrepared c rs time cfg graph input =
      ScalarRoute.analyzePrepared c.base.prior.base.shared.outer.core.exec
        {c.base.prior.iter with edges := CombinedMatch.stepper c.base.prior.base}
        rs time cfg graph input := by
  simp only [analyzePrepared, ScalarRoute.analyzePrepared, worker_exact]

def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (SharedRoute.consume (prepare c rs cfg pattern) fun graph =>
    analyzePrepared c rs time cfg graph input).bind (MatchRoute.finish time cfg pattern input)

theorem execute_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    execute c rs time cfg pattern input = ConstructorMatch.execute c.base rs time cfg pattern input := by
  simp only [execute, ConstructorMatch.execute, prepare_exact, analyze_prepared_exact,
    ScalarRoute.analyze_prepared_exact]

variable {rs : Resources} {time : Public.Time} {cfg : NativeConfig} {pattern input : String}

theorem public_eq (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input :=
  (execute_exact c rs time cfg pattern input).trans (ConstructorMatch.public_eq c.base domain)

/-- The public correspondence includes parse/build identity, the timed
worker trace, the full validated report, and the early diagnostic arms. -/
theorem complete (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  rw [execute_exact]
  exact ConstructorMatch.complete c.base domain

theorem early (c : Certificate files) (size : pattern.utf8ByteSize < 2^64)
    {diagnostic : MatchRelA4Unsupported.FrontendError} (failed : Parse.run cfg pattern = .error diagnostic) :
    execute c rs time cfg pattern input = MatchRoute.finish time cfg pattern input (.error diagnostic) :=
  (execute_exact c rs time cfg pattern input).trans (ConstructorMatch.early c.base size failed)

end RegexRel.SourceMatch.Trust.DecodedMatch
