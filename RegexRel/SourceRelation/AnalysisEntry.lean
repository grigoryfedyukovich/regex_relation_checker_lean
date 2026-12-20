module

public import RegexRel.SourceRelation.Analysis
public import RegexRel.SourceRelation.Routes
public import RegexRel.SourceRelation.Pin

@[expose] public section
namespace RegexRel.SourceRelation

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open RustNfaBackend (BackendReport)
open RustSearchExpand (ObservationSupply)
open RustSearchMachine (ProductQuery)
open RegexAbsenceCertificate (Prepared)
open SourceMatch

def gate (mir : String) (route : Route) (cfg : NativeConfig) : Bool :=
  Pin.check mir && decide (route = canonical) && decide (cfg.alphabet = .ascii) &&
    decide (0 < cfg.cap.toNat)

theorem gate_exact (mir : String) (route : Route) (cfg : NativeConfig) :
    gate mir route cfg = true ↔ Pin.check mir = true ∧ route.admitted cfg := by
  simp [gate, Route.admitted, and_assoc]

inductive AnalysisReturn where
  | frontend (failure : FrontendFailure)
  | invalidWitness (text : String)
  | success (report : BackendReport)

def finish (cfg : NativeConfig) (clock : ObservationSupply) (built : Prepared) : Option AnalysisReturn :=
  (attemptPrepared built cfg.cap.toNat cfg.deadline.toNat clock).map
    (fun r => match r with | .ok report => .success report | .error text => .invalidWitness text)

/-- Canonical typed translation gated by the checked analysis MIR blocks and
effective CLI route. Operand reserves express available normal allocation. -/
def analyzeBinary (mir : String) (route : Route) (cfg : NativeConfig) (kind : ProductQuery)
    (left right : String) (leftReserve rightReserve : Resources) (clock : ObservationSupply) :
    Option AnalysisReturn :=
  if gate mir route cfg then
    match parsePair cfg left right with
    | .error failure => some (.frontend failure)
    | .ok trees => (buildPair kind leftReserve rightReserve trees).bind (finish cfg clock)
  else none

def analyzeEmpty (mir : String) (route : Route) (cfg : NativeConfig) (pattern : String)
    (reserve : Resources) (clock : ObservationSupply) : Option AnalysisReturn :=
  if gate mir route cfg then
    match Parse.run cfg pattern with
    | .error failure => some (.frontend (frontendFailure .regex failure))
    | .ok tree => (buildOne reserve tree).bind (finish cfg clock)
  else none

theorem gate_failure (mir : String) (route : Route) (cfg : NativeConfig)
    (failed : ¬ (Pin.check mir ∧ route.admitted cfg)) (kind : ProductQuery) (left right : String)
    (leftReserve rightReserve : Resources) (clock : ObservationSupply) :
    analyzeBinary mir route cfg kind left right leftReserve rightReserve clock = none ∧
    analyzeEmpty mir route cfg left leftReserve clock = none := by
  have disabled : ¬ gate mir route cfg = true := fun accepted => failed ((gate_exact _ _ _).mp accepted)
  simp [analyzeBinary, analyzeEmpty, disabled]

theorem finish_accepted (cfg : NativeConfig) (clock : ObservationSupply) (built : Prepared)
    (report : BackendReport)
    (ran : analyzePrepared built cfg.cap.toNat cfg.deadline.toNat clock = some report) :
    finish cfg clock built = some (.success report) := by
  unfold analyzePrepared at ran
  unfold finish
  cases result : attemptPrepared built cfg.cap.toNat cfg.deadline.toNat clock with
  | none => simp [result] at ran
  | some decision => cases decision <;> simp_all [Except.toOption]

end RegexRel.SourceRelation
