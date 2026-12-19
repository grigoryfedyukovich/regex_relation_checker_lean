module

public import RegexRel.MatchRelA4MatchReportLeaves

@[expose] public section
namespace RegexRel.MatchRelA4BaseReport

open MatchRelA4MatchReport (Query BaseArguments)
open MatchReport (Evidence RawResult)
open MatchCLI (Status)
open MatchJSON (Settings)
open MatchRelA4ReportLeaves (runTiming pinnedTiming Regs)

inductive Value where
  | number (n : Nat)
  | text (s : String)
  | flag (b : Bool)
  | query (q : Query)
  | status (s : Status)
  | witness (w : Option Evidence)
  | rightStates (n : Option Nat)
  | strings (xs : List String)
  | absent
  | backend
  | reference (reg : Nat)
  | row (fields : List Value)

def Value.field (v : Value) (index : Nat) : Option Value :=
  match v with
  | .row fields => fields[index]?
  | _ => none

inductive Operand where
  | reg (slot : Nat)
  | field (slot index : Nat)
  | literal (value : Value)

def Operand.read (regs : Regs Value) : Operand → Option Value
  | .reg slot => regs.get slot
  | .field slot index => (regs.get slot).bind (·.field index)
  | .literal value => some value

inductive Assignment where
  | read (dest : Nat) (value : Operand)
  | borrow (dest source : Nat)
  | aggregate (dest : Nat) (fields : List Operand)

def write (regs : Regs Value) : Assignment → Option (Regs Value)
  | .read dest src => (src.read regs).map fun v => (dest, v) :: regs
  | .borrow dest src => (regs.get src).map fun _ => (dest, .reference src) :: regs
  | .aggregate dest args => (args.mapM (Operand.read regs)).map fun xs => (dest, .row xs) :: regs

inductive Call where
  | millis | defaultU128 | defaultTimings | refresh | name | version | orientation
  | selection | own | assumptions | semantics | witnessOrder

inductive Terminator where
  | call (dest : Nat) (kind : Call) (args : List Operand) (next : Nat)
  | drop (slot next : Nat)
  | ret

structure Block where
  writes : List Assignment
  endWith : Terminator

structure Runtime where
  millis : Nat → Nat
  own : String → String
  defaultU128 : Nat
  name : String
  version : String
  orientation : String
  selection : Value
  witnessOrder : String
  assumptions : Value
  dropOutcome : Bool

def phasesFromFields : List Value → Option (List Nat)
  | [] => some []
  | .number n :: tail => (phasesFromFields tail).map (n :: ·)
  | _ => none

def extraCall (runtime : Runtime) (regs : Regs Value) :
    Call → List Value → Option (Value × Regs Value)
  | .millis, [.reference slot] => do
    let .number duration ← regs.get slot | none
    return (.number (runtime.millis duration), regs)
  | .defaultU128, [] => some (.number runtime.defaultU128, regs)
  | .refresh, [.reference slot] => do
    let .row fields ← regs.get slot | none
    let raw ← phasesFromFields fields
    let updated ← runTiming pinnedTiming raw
    return (.absent, (slot, .row (updated.map Value.number)) :: regs)
  | .name, [.backend] => some (.text runtime.name, regs)
  | .version, [.backend] => some (.text runtime.version, regs)
  | .orientation, [.backend] => some (.text runtime.orientation, regs)
  | .selection, [.backend] => some (runtime.selection, regs)
  | .witnessOrder, [.backend] => some (.text runtime.witnessOrder, regs)
  | .own, [.text text] => some (.text (runtime.own text), regs)
  | .assumptions, [.row _] => some (runtime.assumptions, regs)
  | _, _ => none

abbrev External := Regs Value → Call → List Value → Option (Value × Regs Value)

def eval (body : List Block) (runtime : Runtime) (externalCall : External) :
    Nat → Nat → Regs Value → Option Value
  | 0, _, _ => none
  | fuel + 1, pc, regs => do
    let block ← body[pc]?
    let regs ← block.writes.foldlM write regs
    match block.endWith with
    | .ret => regs.get 0
    | .drop slot next =>
      let _ ← regs.get slot
      if runtime.dropOutcome then
        eval body runtime externalCall fuel next (regs.filter (fun row => row.1 != slot))
      else none
    | .call dest kind args next =>
      let args ← args.mapM (Operand.read regs)
      let (value, regs) ← externalCall regs kind args
      eval body runtime externalCall fuel next ((dest, value) :: regs)

def run (body : List Block) (runtime : Runtime) (externalCall : External) (regs : Regs Value) :
    Option Value :=
  eval body runtime externalCall body.length 0 regs

def configValue (cfg : Settings) : Value :=
  .row [.flag cfg.ascii, .number cfg.cap, .number cfg.timeout, .number cfg.repeatBound, .flag cfg.dotNewline]

def outcomeValue (r : RawResult) : Value :=
  .row [.absent, .absent, .absent, .number r.visited, .number r.generated,
    .number r.analysis, .number r.extraction]

def inputs {Backend : Type} (a : BaseArguments Settings Nat Backend) : Regs Value :=
  [(1, .query a.query), (2, .status a.verdict), (3, .witness a.witness), (4, .text a.id),
    (5, .text a.message), (6, .number a.leftStates), (7, .rightStates a.rightStates),
    (8, outcomeValue a.outcome), (9, configValue a.config), (10, .number a.parseElapsed),
    (11, .number a.buildElapsed), (12, .backend)]

theorem eval_call_failed {body : List Block} {runtime : Runtime} {externalCall : External}
    {fuel pc dest next : Nat} {regs written : Regs Value} {kind : Call}
    {block : Block} {args : List Operand} {values : List Value}
    (fetch : body[pc]? = some block) (writeOk : block.writes.foldlM write regs = some written)
    (term : block.endWith = .call dest kind args next)
    (readOk : args.mapM (Operand.read written) = some values)
    (failed : externalCall written kind values = none) :
    eval body runtime externalCall (fuel + 1) pc regs = none := by
  simp [eval, fetch, writeOk, term, readOk, failed]

end RegexRel.MatchRelA4BaseReport
