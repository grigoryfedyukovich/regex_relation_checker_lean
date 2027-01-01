import RegexRel.OneReader.RelationOutcomeCapture

/-! The shared actual relation-report services. Only standard-library
operations are modeled here; Witness::new, base_report, metadata,
assumptions, timing refresh and semantics execute their checked bodies.
No typed report result is returned by a first-party callback. -/
namespace RegexRel.OneReader.RelationOutcome
open RelationOutcomeCapture
open RustSearchMachine (Query ProductQuery)
open RustNfaArena (Nfa)
open MatchRelA4BaseReport (Runtime Value)
open MatchReport (RawResult Evidence)
open MatchJSON (Settings)
open MatchRelA4ReportLeaves (standardWitnessCalls witnessNew)
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

def queryValue : Query → Val
  | .single _ => .node "Empty" []
  | .product .overlap .. => .node "Overlap" []
  | .product .inclusion .. => .node "Includes" []
  | .product .equivalence .. => .node "Equivalent" []

def tagNumber : String → Nat
  | "Found" | "Empty" => 0
  | "Exhausted" | "Overlap" => 1
  | "StateLimit" | "Includes" => 2
  | "Timeout" | "Equivalent" => 3
  | "Unsupported" | "Match" => 4
  | _ => 5

def readOptionalString (s : Store) (ref : Val) : Option Val := do
  let (none,v) ← receiver s ref | none
  let _ ← MatchOutcomePacket.readStringOption v
  return v

def world (img : Array String) (r : Runtime) (enc : Value → Val) : World where
  tagNumber := tagNumber
  const name := if name == "report::relation::IN_LANGUAGE" then some (.str "in_language") else none
  call name args s :=
    match name,args with
    | "std::option::Option::<std::string::String>::as_deref",[a] =>
        (readOptionalString s a).map (·,s)
    | "<std::option::Option<std::string::String> as Clone>::clone",[a] =>
        (readOptionalString s a).map (·,s)
    | "std::option::Option::<&str>::unwrap_or",[a,.str b] => do
        let x ← MatchOutcomePacket.readStringOption a
        return (.str (x.getD b),s)
    | "std::option::Option::<std::string::String>::unwrap_or_default",[a] => do
        let x ← MatchOutcomePacket.readStringOption a
        return (.str (x.getD ""),s)
    | "Witness::new::<&str>",[.str value,.str relation] =>
        (ReportHelpers.witnessBody.invoke img (ReportHelpers.witnessWorld standardWitnessCalls)
          (ReportHelpers.witnessInput BaseReport.scratch value relation)).map (·,s)
    | "Vec::<State>::len",[a] => do
        let (none,.node "Vec" xs) ← receiver s a | none
        return (.nat xs.length,s)
    | "base_report",args =>
        (ReportBackendMetadata.baseInvokeArgs img r enc s args).map (·,s)
    | _,_ => none

structure Request where
  task : Query
  outcome : RawResult
  config : Settings
  parseElapsed : Nat
  buildElapsed : Nat

def selectedBody : Query → ReportHelpers.CheckedBody
  | .single _ => emptyBody
  | .product .. => binaryBody

def admitted (img : Array String) (q : Query) : Bool :=
  (selectedBody q).check img && BaseReport.admitted img && ReportHelpers.witnessBody.check img &&
    ReportAssumptions.gate img && ReportBackendMetadata.gate img

def frame (q : Request) (s : Store) : Store :=
  let owners := s.set 62 (BaseReport.configValue q.config)
  let tail := [BaseReport.outcomeValue q.outcome,.ref 62 [],.nat q.parseElapsed,.nat q.buildElapsed,BaseReport.backendToken]
  match q.task with
  | .single g =>
    ((([Val.ref 60 []] ++ tail).zipIdx 1).foldl (fun t (v,i) => t.set i v) (owners.set 60 (MatchOutcome.graphValue g)))
  | .product _ l r =>
    ((([queryValue q.task,.ref 60 [],.ref 61 []] ++ tail).zipIdx 1).foldl
      (fun t (v,i) => t.set i v) ((owners.set 60 (MatchOutcome.graphValue l)).set 61 (MatchOutcome.graphValue r)))

/-- Actual interpreter, starting at the capture's own bb0. -/
def invoke (img : Array String) (r : Runtime) (enc : Value → Val) (q : Request) : Option Val := do
  guard (admitted img q.task)
  let code ← compile (selectedBody q.task).capture.text
  let s ← run (world img r enc) code code.length 0 (frame q BaseReport.scratch)
  return s 0

def sizes : Query → Nat × Option Nat
  | .single g => (g.states.length,none)
  | .product _ l r => (l.states.length,some r.states.length)

def verdict : Query → MatchReport.Code → MatchCLI.Status
  | _, .limit | _, .timeout | _, .unsupported => .unknown
  | .product .overlap .., .found => .yes
  | .product .overlap .., .exhausted => .no
  | _, .found => .no
  | _, .exhausted => .yes

def diagnostic : Query → MatchReport.Code → String × String
  | _, .unsupported => ("RR_UNSUPPORTED","this backend does not implement this entry point directly (internal error)")
  | _, .timeout => ("RR_TIMEOUT","analysis reached the configured timeout")
  | .single _, .limit => ("RR_STATE_LIMIT","analysis reached the configured state limit")
  | .product .., .limit => ("RR_STATE_LIMIT","analysis reached the configured product-state limit")
  | .single _, .exhausted => ("RR_EMPTY","the language is empty")
  | .single _, .found => ("RR_EMPTY_WITNESS","the language is not empty")
  | .product .overlap .., .exhausted => ("RR_OVERLAP_EMPTY","the two languages are disjoint")
  | .product .overlap .., .found => ("RR_OVERLAP_NONEMPTY","the two languages overlap")
  | .product .inclusion .., .exhausted => ("RR_INCLUDED","the left language is included in the right language")
  | .product .inclusion .., .found => ("RR_INCLUDE_COUNTEREXAMPLE","the left language is not included in the right language")
  | .product .equivalence .., .exhausted => ("RR_EQUIVALENT","the two languages are equivalent")
  | .product .equivalence .., .found => ("RR_EQUIV_COUNTEREXAMPLE","the two languages are not equivalent")

def witnessRelation (q : Query) (raw : RawResult) : String :=
  match q with
  | .single _ => "in_language"
  | .product .. => raw.relation.getD "counterexample"

def witness (q : Query) (raw : RawResult) : Option Evidence :=
  if raw.code = .found then some (witnessNew (raw.witness.getD "") (witnessRelation q raw)) else none

def baseInput (q : Request) : BaseReport.Input Unit :=
  ⟨.match,verdict q.task q.outcome.code,witness q.task q.outcome,
    (diagnostic q.task q.outcome.code).1,(diagnostic q.task q.outcome.code).2,
    (sizes q.task).1,(sizes q.task).2,q.outcome,q.config,q.parseElapsed,q.buildElapsed,()⟩

def baseArgs (q : Request) : List Val :=
  queryValue q.task :: (BaseReport.argumentValues (baseInput q) (.ref 62 [])).drop 1

/-- Expected nested call with actual query, outcome, timings and config;
the entire checked BaseReport body still runs. -/
def baseResult (img : Array String) (r : Runtime) (enc : Value → Val) (q : Request) : Option Val :=
  ReportBackendMetadata.baseInvokeArgs img r enc
    (BaseReport.scratch.set 62 (BaseReport.configValue q.config)) (baseArgs q)

theorem base_call_same (img : Array String) (r : Runtime) (enc : Value → Val) (q : Request)
    (s : Store) (cfg : s 62 = BaseReport.configValue q.config) :
    ReportBackendMetadata.baseInvokeArgs img r enc s (baseArgs q) = baseResult img r enc q := by
  simp [ReportBackendMetadata.baseInvokeArgs,baseResult,baseArgs,BaseReport.argumentValues,
    BaseReport.enterArgs,receiver,cfg,Store.set,sub]

end RegexRel.OneReader.RelationOutcome
