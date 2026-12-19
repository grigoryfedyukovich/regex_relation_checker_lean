module

public import RegexRel.MatchReport

@[expose] public section
namespace RegexRel.MatchRelA4MatchReport

open MatchCLI (Status)
open MatchReport (Code Evidence RawResult)

structure Branch where
  verdict : Status
  useWitness : Bool
  id : String
  message : String

/-- The five arms are in status discriminant order. The promoted verdict
and relation constant are independently checked inputs to the image. -/
structure Image where
  found : Branch
  exhausted : Branch
  limit : Branch
  timeout : Branch
  unsupported : Branch
  attachOn : Status
  relation : String

def Image.branch (image : Image) : Code → Branch
  | .found => image.found
  | .exhausted => image.exhausted
  | .limit => image.limit
  | .timeout => image.timeout
  | .unsupported => image.unsupported

inductive Query where
  | «match»
  deriving DecidableEq

structure BaseArguments (Config Duration Backend : Type) where
  query : Query
  verdict : Status
  witness : Option Evidence
  id : String
  message : String
  leftStates : Nat
  rightStates : Option Nat
  outcome : RawResult
  config : Config
  parseElapsed : Duration
  buildElapsed : Duration
  backend : Backend

/-- Calls at the artifact boundary plus reads and the diagnostic write
on the caller's report representation. -/
structure Calls (Graph Config Duration Backend Report : Type) where
  leftSize : Graph → Nat
  witnessNew : String → String → Evidence
  baseReport : BaseArguments Config Duration Backend → Report
  verdict : Report → Status
  writeInput : Report → String → Report

def arguments {Graph Config Duration Backend Report : Type}
    (image : Image) (calls : Calls Graph Config Duration Backend Report)
    (g : Graph) (outcome : RawResult) (cfg : Config) (parse build : Duration) (backend : Backend) :
    BaseArguments Config Duration Backend :=
  let arm := image.branch outcome.code
  let witness := if arm.useWitness then outcome.witness.map (calls.witnessNew · image.relation) else none
  ⟨.match,arm.verdict,witness,arm.id,arm.message,calls.leftSize g,none,outcome,cfg,parse,build,backend⟩

def execute {Graph Config Duration Backend Report : Type}
    (image : Image) (calls : Calls Graph Config Duration Backend Report)
    (g : Graph) (input : String) (outcome : RawResult) (cfg : Config)
    (parse build : Duration) (backend : Backend) : Report :=
  let report := calls.baseReport (arguments image calls g outcome cfg parse build backend)
  if calls.verdict report = image.attachOn then calls.writeInput report input else report

/-- The diagnostic update is controlled by the verdict returned by the
base constructor. Every argument to that constructor has the fixed Match
query, absent right graph, and branch-selected fields. -/
theorem base_arguments_exact {Graph Config Duration Backend Report : Type}
    (image : Image) (calls : Calls Graph Config Duration Backend Report)
    (g : Graph) (outcome : RawResult) (cfg : Config) (parse build : Duration) (backend : Backend) :
    let a := arguments image calls g outcome cfg parse build backend
    a.query = .match ∧ a.leftStates = calls.leftSize g ∧ a.rightStates = none ∧
      a.outcome = outcome ∧ a.config = cfg ∧ a.parseElapsed = parse ∧ a.buildElapsed = build ∧
      a.backend = backend ∧ a.verdict = (image.branch outcome.code).verdict ∧
      a.id = (image.branch outcome.code).id ∧ a.message = (image.branch outcome.code).message ∧
      a.witness = (if (image.branch outcome.code).useWitness
        then outcome.witness.map (calls.witnessNew · image.relation) else none) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end RegexRel.MatchRelA4MatchReport
