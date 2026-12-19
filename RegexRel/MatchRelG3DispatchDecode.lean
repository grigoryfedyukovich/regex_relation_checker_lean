module

public import RegexRel.MatchOrient

@[expose] public section
namespace RegexRel.MatchRelG3Dispatch

open RustPublicRoutes (Backend Engine)
open RustPublicMembership (Implementation)
open RustAstAdapter (Expr)
open RustNfaArena (Nfa)
open MatchReport (RawResult)

inductive Arm where
  | native (engine : Engine)
  | chooseInner
  deriving DecidableEq

/-- The checked typed fields of the CLI factory after configuration and Match
command admission. Array bounds retain a failure edge for malformed images. -/
structure Factory where
  native : Array Arm
  abstraction : Array Engine
  orientation : Array MatchOrient.Mode
  abstractionBudget : Nat
  swapMatchFields : Bool

def backendTag : RegexConfig.Backend → Nat
  | .automata => 0
  | .reversal => 1
  | .minimized => 2
  | .derivatives => 3
  | .antimirov => 4
  | .abstraction => 5
  | .antichain => 6
  | .hkc => 7
  | .portfolio => 8

def innerTag : RegexConfig.InnerBackend → Nat
  | .automata => 0
  | .minimized => 1
  | .derivatives => 2
  | .antimirov => 3
  | .antichain => 4
  | .hkc => 5

def orientationTag : RegexConfig.Orientation → Nat
  | .forward => 0
  | .reversed => 1
  | .auto => 2

def Factory.backend (factory : Factory) (backend : RegexConfig.Backend) (inner : RegexConfig.InnerBackend) :
    Option Backend := do
  match ← factory.native[backendTag backend]? with
  | .native engine => return .native engine
  | .chooseInner =>
    let engine ← factory.abstraction[innerTag inner]?
    return .abstraction engine

structure MatchCall where
  backend : Backend
  orientation : MatchOrient.Mode
  pattern : String
  subject : String
  deriving DecidableEq

def Factory.matchCall (factory : Factory) (selection : RegexConfig.Selection)
    (pattern subject : String) : Option MatchCall := do
  let backend ← factory.backend selection.backend selection.inner
  let orientation ← factory.orientation[orientationTag selection.orientation]?
  return if factory.swapMatchFields then ⟨backend, orientation, subject, pattern⟩
    else ⟨backend, orientation, pattern, subject⟩

inductive ResidualWorker where
  | brzozowski | antimirov
  deriving DecidableEq

inductive Method where
  | inheritedNfa
  | overrides (worker : ResidualWorker)
  deriving DecidableEq

def Method.implementation : Method → Implementation
  | .inheritedNfa => .nfa
  | .overrides .brzozowski => .derivative
  | .overrides .antimirov => .antimirov

/-- The concrete trait impls which define an override are listed explicitly.
Every other admitted engine and every abstraction wrapper uses the trait
body independently of its binary delegation. -/
structure MethodTable where
  automata : Method
  reversal : Method
  minimized : Method
  derivatives : Method
  antimirov : Method
  antichain : Method
  hkc : Method
  portfolio : Method
  abstraction : Method

def MethodTable.select (table : MethodTable) : Backend → Method
  | .native .automata => table.automata
  | .native .reversal => table.reversal
  | .native .minimized => table.minimized
  | .native .derivative => table.derivatives
  | .native .antimirov => table.antimirov
  | .native .antichain => table.antichain
  | .native .hkc => table.hkc
  | .native .portfolio => table.portfolio
  | .abstraction _ => table.abstraction

structure WorkerCalls (Config : Type) where
  nfa : Nfa → String → Config → Option RawResult
  brzozowski : Expr → String → Config → Option RawResult
  antimirov : Expr → String → Config → Option RawResult

def Method.run (method : Method) (workers : WorkerCalls Config) (expr : Expr)
    (graph : Nfa) (subject : String) (config : Config) : Option RawResult :=
  match method with
  | .inheritedNfa => workers.nfa graph subject config
  | .overrides .brzozowski => workers.brzozowski expr subject config
  | .overrides .antimirov => workers.antimirov expr subject config

def MethodTable.dispatch (table : MethodTable) (workers : WorkerCalls Config)
    (backend : Backend) (expr : Expr) (graph : Nfa) (subject : String) (config : Config) : Option RawResult :=
  (table.select backend).run workers expr graph subject config

theorem missing_factory_arm (factory : Factory) (backend : RegexConfig.Backend)
    (inner : RegexConfig.InnerBackend) (missing : factory.native[backendTag backend]? = none) :
    factory.backend backend inner = none := by
  simp [Factory.backend, missing]

end RegexRel.MatchRelG3Dispatch
