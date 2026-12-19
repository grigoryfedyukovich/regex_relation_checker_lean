module

public import RegexRel.MatchRelA4Linked
public import RegexRel.MatchSource

@[expose] public section

namespace RegexRel.MatchRelC3Timed

open RustNfaArena (Nfa)
open RustPublicParsedMatch (sourceWord)
open MatchRelA4Matches (Methods)
open MatchSource (Samples asNanos nanos millis)
open RustNfaMatch (Position Report Stop)

inductive Compare where
  | ge | gt
  deriving DecidableEq, Repr

def Compare.test : Compare → Nat → Nat → Bool
  | .ge, value, limit => decide (limit ≤ value)
  | .gt, value, limit => decide (limit < value)

inductive Status where
  | found | exhausted | stateLimit | timeout
  deriving DecidableEq, Repr

inductive TextValue where
  | absent | original | relation
  deriving DecidableEq, Repr

def TextValue.read (value : TextValue) (subject relation : String) : Option String :=
  match value with
  | .absent => none
  | .original => some subject
  | .relation => some relation

inductive Counter where
  | visited | generated
  deriving DecidableEq, Repr

def Counter.read (which : Counter) (visited generated : Nat) : Nat :=
  match which with
  | .visited => visited
  | .generated => generated

structure Layout where
  status : Status
  witness : TextValue
  relation : TextValue
  visited : Counter
  generated : Counter
  extractionMs : Nat
  deriving DecidableEq, Repr

structure BackendResult where
  status : Status
  witness : Option String
  relation : Option String
  visitedStates : Nat
  generatedTransitions : Nat
  analysisMs : Nat
  witnessExtractionMs : Nat
  deriving DecidableEq, Repr

def Layout.pack (layout : Layout) (relation subject : String) (visited generated ns : Nat) :
    BackendResult :=
  ⟨layout.status, layout.witness.read subject relation, layout.relation.read subject relation,
    layout.visited.read visited generated, layout.generated.read visited generated, millis ns,
    layout.extractionMs⟩

/-- Recognized register and CFG patterns lower to these program choices.
The check of the discarded temporaries is part of the textual extractor. -/
structure Program where
  deadlineTest : Compare
  expiresWhen : Bool
  increment : Nat
  capacityTest : Compare
  refusesWhen : Bool
  findsWhen : Bool
  relation : String
  timeout : Layout
  limit : Layout
  found : Layout
  exhausted : Layout
  deriving DecidableEq, Repr

/-- The default entry has one call followed by returning the receiving local. -/
structure DefaultEntry where
  graphLocal : Nat
  subjectLocal : Nat
  configLocal : Nat
  resultLocal : Nat
  continuation : Nat
  deriving DecidableEq, Repr

def DefaultEntry.forwards (p : DefaultEntry) : Bool :=
  p.graphLocal == 3 && p.subjectLocal == 4 && p.configLocal == 5 &&
    p.resultLocal == 0 && p.continuation == 1

structure Invocation where
  graph : Nfa
  slots : Nat
  cap : Nat
  deadlineMs : Nat
  subject : String
  samples : Samples

structure Running where
  position : Position
  generated : Nat
  reads : Nat

inductive Fault where
  | callFailed
  | overflow
  | unsupportedEntry
  deriving DecidableEq, Repr

/-- The report is the returned Rust value's projection. The worker state
and elapsed read count are separate instrumentation. -/
structure Execution where
  report : BackendResult
  worker : Report
  elapsedReads : Nat

def checkedIncrement (width current amount : Nat) : Except Fault Nat :=
  if current + amount < width then .ok (current + amount) else .error .overflow

theorem checked_increment_exact {width current amount : Nat} (fits : current + amount < width) :
    checkedIncrement width current amount = .ok (current + amount) := by
  simp [checkedIncrement, fits]

theorem checked_increment_aborts {width current amount : Nat} (full : width ≤ current + amount) :
    checkedIncrement width current amount = .error .overflow := by
  simp [checkedIncrement, Nat.not_lt_of_ge full]

def emit (code : Program) (layout : Layout) (inputs : Invocation) (atRead : Running)
    (stop : Stop) (duration : Nat) : Execution :=
  ⟨layout.pack code.relation inputs.subject atRead.position.seen.card atRead.generated duration,
    ⟨stop, atRead.position, atRead.reads, atRead.generated⟩, atRead.reads + 1⟩

def requireCall (result : Option α) : Except Fault α :=
  match result with
  | none => .error .callFailed
  | some value => .ok value

/-- Interpret the recognized loop and return groups. The terminal call
consumes an elapsed sample independently of the condition's poll. -/
def runLoop (code : Program) (calls : Methods) (inputs : Invocation) :
    List Scalar → Running → Except Fault Execution
  | [], s => do
    let duration := nanos inputs.samples s.reads
    let answer ← requireCall (calls.accept inputs.graph s.position.subset)
    let layout := if answer = code.findsWhen then code.found else code.exhausted
    return emit code layout inputs s (.decided answer) duration
  | ch :: tail, s => do
    let sampled := nanos inputs.samples s.reads
    let polled := {s with reads := s.reads + 1}
    if code.deadlineTest.test sampled (asNanos inputs.deadlineMs) = code.expiresWhen then
      return emit code code.timeout inputs polled .timeout (nanos inputs.samples polled.reads)
    else
      let generated ← checkedIncrement (2^64) s.generated code.increment
      let next ← requireCall (calls.advance inputs.graph inputs.slots s.position.subset ch)
      let charged := {polled with generated}
      if next ∉ s.position.seen ∧
          code.capacityTest.test s.position.seen.card inputs.cap = code.refusesWhen then
        return emit code code.limit inputs charged (.stateLimit next) (nanos inputs.samples charged.reads)
      else
        runLoop code calls inputs tail {charged with position := RustNfaMatch.advance s.position next}

/-- The initial elapsed origin and the deadline conversion use the shared
clock model. Start installs the singleton seen set before the first poll. -/
def execute (code : Program) (calls : Methods) (inputs : Invocation) : Except Fault Execution := do
  let initial ← requireCall (calls.start inputs.graph inputs.slots)
  runLoop code calls inputs (sourceWord inputs.subject) ⟨RustNfaMatch.initial initial, 0, 0⟩

def executeDefault (entry : DefaultEntry) (code : Program) (calls : Methods)
    (inputs : Invocation) : Except Fault Execution :=
  if entry.forwards then execute code calls inputs else .error .unsupportedEntry

theorem execute_default_forwards {entry : DefaultEntry} (exactEntry : entry.forwards = true)
    (code : Program) (calls : Methods) (inputs : Invocation) :
    executeDefault entry code calls inputs = execute code calls inputs := by
  simp [executeDefault, exactEntry]

end RegexRel.MatchRelC3Timed
