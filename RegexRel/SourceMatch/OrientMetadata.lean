module

public import RegexRel.SourceMatch.OrientDispatch
public import RegexRel.SourceMatch.ConfigMetadata

@[expose] public section

namespace RegexRel.SourceMatch.Orient

open RegexConfig (Selection InnerBackend)
open RustPublicRoutes (Backend)
open RustParserRecursive (Parsed)
open RustNfaArena (Resources Nfa NfaWF)
open MatchRelG3Dispatch (WorkerCalls runConfigured configured_match_dispatch
  capturedFactory captured_match_fields)
open MatchRelA4BaseReport (Runtime Value runAssumptions pinnedAssumptions)
open MatchRelC1ReverseSeed (cloneLabel clone_label_exact)
open MatchOrient (Mode mode select)
open MatchCLI (Request)

/-- The object passed to the wrapper owns the metadata, even when it
inherits the default Match method or carries a boxed abstraction inner. -/
def name : Backend → String
  | .native .automata => "in_process_automata"
  | .native .reversal => "reversal"
  | .native .minimized => "minimized_dfa"
  | .native .derivative => "brzozowski_derivatives"
  | .native .antimirov => "antimirov"
  | .native .antichain => "antichain"
  | .native .hkc => "hkc"
  | .native .portfolio => "portfolio"
  | .abstraction _ => "abstraction"

/-- The pinned build expands CARGO_PKG_VERSION to 0.1.2. Antimirov
instead returns its own literal. -/
def version : Backend → String
  | .native .antimirov => "1"
  | _ => "0.1.2"

def innerRuntime (b : Backend) (q : Request) : Runtime :=
  let cfg := MatchJSON.settings q.policy q.cap q.deadline
  ⟨id, id, 0, name b, version b,
    (match b with | .native .reversal => "auto" | _ => "forward"), .absent,
    "shortest_codepoint_length_then_lowest_scalar_value",
    .strings (runAssumptions pinnedAssumptions cfg), true⟩

def reversedOrder (b : Backend) (q : Request) : String :=
  match b with
  | .native .automata => (innerRuntime b q).witnessOrder
  | _ => "shortest_codepoint_length_then_orientation_specific_tie_break"

def getters (b : Backend) (m : Mode) (cell : Option Value) (q : Request) : Runtime :=
  Config.wrapperRuntime (innerRuntime b q) (reversedOrder b q) m cell

def runtime (sel : Selection) (q : Request) : Runtime :=
  getters (select sel.backend sel.inner) (mode sel.orientation) none q

theorem runtime_eq (sel : Selection) (q : Request) :
    runtime sel q = MatchRelG3Measured.metadata sel q := by
  rcases sel with ⟨b,i,m⟩
  cases b <;> cases m <;> rfl

/-- Constructor access is available even when parsing fails before Match. -/
theorem factory_runtime (sel : Selection) (q : Request) (s : String) :
    (capturedFactory.matchCall sel q.pattern s).map
      (fun obj => getters obj.backend obj.orientation none q) = some (runtime sel q) := by
  rw [captured_match_fields]
  rfl

theorem runtime_inner (sel : Selection) (other : InnerBackend) (q : Request) :
    runtime {sel with inner := other} q = runtime sel q := by
  rw [runtime_eq, runtime_eq]
  rfl

/-- Exact observable alias relation. Forward Reversal and Auto Reversal
share a direction label, but differ on witness-order metadata. -/
theorem runtime_alias (a b : Selection) (p q : Request) :
    let x := runtime a p
    let y := runtime b q
    (x.name, x.orientation, x.witnessOrder) = (y.name, y.orientation, y.witnessOrder) ↔
      a.backend = b.backend ∧ a.orientation = b.orientation := by
  rw [runtime_eq, runtime_eq]
  have inj : mode a.orientation = mode b.orientation ↔ a.orientation = b.orientation := by
    cases a.orientation <;> cases b.orientation <;> decide
  rw [← inj]
  exact MatchOrient.identified _ _ _ _

/-- Both the initial and returned getter state agree with the measured
report, including for explicit reversed and Auto. The cleanup projection
is included so skipping an eager reverse cannot silently reuse this result. -/
theorem after_dispatch (w : WorkerCalls Request) (sel : Selection) (tree : Parsed)
    (g : Nfa) (s : String) (q : Request) {rs : Resources} (wf : NfaWF rs g)
    {cell raw drops}
    (ok : runConfigured w cloneLabel sel q.pattern s tree.expr g q = some (cell, raw, drops)) :
    cell = none ∧
    drops = (if mode sel.orientation = .reversed then [.subject, .graph, .expression] else []) ∧
    dispatch w sel tree g s q = some raw ∧
    ∀ encode : Unit → Value, getters (select sel.backend sel.inner) (mode sel.orientation)
      (cell.map encode) q = MatchRelG3Measured.metadata sel q := by
  have ret : dispatch w sel tree g s q = some raw := by rw [dispatch, ok]; rfl
  rw [configured_match_dispatch w wf cloneLabel clone_label_exact] at ok
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact ⟨rfl,rfl,ret, fun _ => runtime_eq sel q⟩

end RegexRel.SourceMatch.Orient
