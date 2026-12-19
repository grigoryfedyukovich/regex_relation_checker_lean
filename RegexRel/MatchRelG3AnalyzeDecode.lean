module

public import Init

@[expose] public section
namespace RegexRel.MatchRelG3Analyze

inductive Subject where
  | pattern | input
  deriving DecidableEq, Repr

inductive Phase where
  | parse | build
  deriving DecidableEq, Repr

inductive Query where
  | matchQuery
  deriving DecidableEq, Repr

inductive Cleanup where
  | graph | expression | report
  deriving DecidableEq, Repr

/-- Instructions after projecting the typed reference aliases checked by the
artifact decoder. The integers are original MIR block numbers. -/
inductive Step where
  | start (phase : Phase) (next : Nat)
  | parse (subject : Subject) (next : Nat)
  | parseBranch (ok error invalid : Nat)
  | unreachable
  | classify (next : Nat)
  | readTime (phase : Phase) (next : Nat)
  | classifyBranch (ordinary unsupported : Nat)
  | convertError (next : Nat)
  | unsupported (query : Query) (tag : String) (next : Nat)
  | success (next : Nat)
  | successCleanup (target : Cleanup) (next : Nat)
  | jump (next : Nat)
  | compile (next : Nat)
  | dispatch (subject : Subject) (next : Nat)
  | report (subject : Subject) (first second : Phase) (next : Nat)
  | validate (subject : Subject) (next : Nat)
  | tryBranch (next : Nat)
  | checkBranch (ok error invalid : Nat)
  | residual (next : Nat)
  | cleanup (target : Cleanup) (next : Nat)
  | finish
  deriving DecidableEq, Repr

structure Input (Config Backend : Type) where
  pattern : String
  subject : String
  config : Config
  backend : Backend

def Input.text (input : Input Config Backend) : Subject → String
  | .pattern => input.pattern
  | .input => input.subject

/-- Pure descriptions of the external calls under their normal-return contracts.
An unavailable parser, compiler, backend, report or validation call is separate
from the typed frontend error and typed validation error returned by Rust. -/
structure Calls (Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error : Type) where
  now : Phase → Stamp
  elapsed : Phase → Stamp → Duration
  parse : String → Config → Option (Except Frontend Expr)
  isUnsupported : Frontend → Bool
  convertError : Frontend → Error
  unsupported : Query → String → Frontend → Config → Duration → Backend → Option Report
  compile : Expr → Option Graph
  dispatch : Backend → Expr → Graph → String → Config → Option Outcome
  report : Graph → String → Outcome → Config → Duration → Duration → Backend → Option Report
  validate : Report → Graph → String → Option (Report × Except Error Unit)

structure Frame (Stamp Duration Frontend Expr Graph Outcome Report Error : Type) where
  parseStart : Option Stamp := none
  buildStart : Option Stamp := none
  parseTime : Option Duration := none
  buildTime : Option Duration := none
  parsed : Option (Except Frontend Expr) := none
  unsupported : Option Bool := none
  graph : Option Graph := none
  outcome : Option Outcome := none
  report : Option Report := none
  checked : Option (Except Error Unit) := none
  branched : Option (Except Error Unit) := none
  result : Option (Except Error Report) := none
  drops : List Cleanup := []

def Frame.stamp (frame : Frame Stamp Duration Frontend Expr Graph Outcome Report Error) :
    Phase → Option Stamp
  | .parse => frame.parseStart
  | .build => frame.buildStart

def Frame.time (frame : Frame Stamp Duration Frontend Expr Graph Outcome Report Error) :
    Phase → Option Duration
  | .parse => frame.parseTime
  | .build => frame.buildTime

def Frame.expr (frame : Frame Stamp Duration Frontend Expr Graph Outcome Report Error) :
    Option Expr := do
  match ← frame.parsed with
  | .ok exp => some exp
  | .error _ => none

def Frame.error (frame : Frame Stamp Duration Frontend Expr Graph Outcome Report Error) :
    Option Frontend := do
  match ← frame.parsed with
  | .ok _ => none
  | .error err => some err


def interpretStep
    (calls : Calls Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error)
    (input : Input Config Backend) (s : Frame Stamp Duration Frontend Expr Graph Outcome Report Error)
    (go : Nat → Frame Stamp Duration Frontend Expr Graph Outcome Report Error →
      Option (Except Error Report × List Cleanup)) (step : Step) :
    Option (Except Error Report × List Cleanup) := do
  match step with
  | .start .parse next => go next {s with parseStart := some (calls.now .parse)}
  | .start .build next => go next {s with buildStart := some (calls.now .build)}
  | .parse subject next =>
    let parsed ← calls.parse (input.text subject) input.config
    go next {s with parsed := some parsed}
  | .parseBranch ok error _ =>
    match ← s.parsed with
    | .ok _ => go ok s
    | .error _ => go error s
  | .unreachable => none
  | .classify next =>
    let err ← s.error
    go next {s with unsupported := some (calls.isUnsupported err)}
  | .readTime phase next =>
    let stamp ← s.stamp phase
    let duration := calls.elapsed phase stamp
    match phase with
    | .parse => go next {s with parseTime := some duration}
    | .build => go next {s with buildTime := some duration}
  | .classifyBranch ordinary unsupported =>
    go (if ← s.unsupported then unsupported else ordinary) s
  | .convertError next =>
    let err ← s.error
    go next {s with result := some (.error (calls.convertError err))}
  | .unsupported query tag next =>
    let err ← s.error
    let duration ← s.parseTime
    let report ← calls.unsupported query tag err input.config duration input.backend
    go next {s with report := some report}
  | .success next =>
    let report ← s.report
    go next {s with result := some (.ok report)}
  | .successCleanup target next =>
    let report ← s.report
    go next {s with result := some (.ok report), drops := target :: s.drops}
  | .jump next => go next s
  | .compile next =>
    let exp ← s.expr
    let graph ← calls.compile exp
    go next {s with graph := some graph}
  | .dispatch subject next =>
    let exp ← s.expr
    let graph ← s.graph
    let out ← calls.dispatch input.backend exp graph (input.text subject) input.config
    go next {s with outcome := some out}
  | .report subject first second next =>
    let graph ← s.graph
    let out ← s.outcome
    let parseTime ← s.time first
    let buildTime ← s.time second
    let report ← calls.report graph (input.text subject) out input.config parseTime buildTime input.backend
    go next {s with report := some report}
  | .validate subject next =>
    let report ← s.report
    let graph ← s.graph
    let (result, checked) ← calls.validate report graph (input.text subject)
    go next {s with report := some result, checked := some checked}
  | .tryBranch next =>
    let checked ← s.checked
    go next {s with branched := some checked}
  | .checkBranch ok error _ =>
    match ← s.branched with
    | .ok () => go ok s
    | .error _ => go error s
  | .residual next =>
    match ← s.branched with
    | .ok _ => none
    | .error error => go next {s with result := some (.error error)}
  | .cleanup target next => go next {s with drops := target :: s.drops}
  | .finish => do
    return (← s.result, s.drops.reverse)

def execute (program : Array Step)
    (calls : Calls Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error)
    (input : Input Config Backend) :
    Nat → Nat → Frame Stamp Duration Frontend Expr Graph Outcome Report Error →
      Option (Except Error Report × List Cleanup)
  | 0, _, _ => none
  | fuel + 1, pc, s => do
    let step : Step ← program[pc]?
    interpretStep calls input s (execute program calls input fuel) step

theorem execute_block {program : Array Step} {pc : Nat} {step : Step}
    (read : program[pc]? = some step)
    (calls : Calls Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error)
    (input : Input Config Backend) (fuel : Nat)
    (state : Frame Stamp Duration Frontend Expr Graph Outcome Report Error) :
    execute program calls input (fuel + 1) pc state =
      interpretStep calls input state (execute program calls input fuel) step := by
  rw [execute, read]
  rfl

def run (program : Array Step)
    (calls : Calls Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error)
    (input : Input Config Backend) : Option (Except Error Report × List Cleanup) :=
  execute program calls input 27 0 {}

theorem empty_program_unavailable
    (calls : Calls Config Backend Stamp Duration Frontend Expr Graph Outcome Report Error)
    (input : Input Config Backend) :
    run #[] calls input = none := rfl

attribute [irreducible] execute

end RegexRel.MatchRelG3Analyze
