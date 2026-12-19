module

public import RegexRel.MatchRelG3DispatchCaptured
public import RegexRel.MatchRelG3OrientationRefine

@[expose] public section
namespace RegexRel.MatchRelG3Dispatch

open RustPublicRoutes (Backend Engine)
open RustPublicMembership (Implementation)
open RustAstAdapter (Expr CheckedSet)
open RustNfaArena (Nfa NfaWF Resources)
open MatchReport (RawResult)
open MatchOrient (mode orient send receive)
open MatchRelG3Orientation (forwardCalls)

theorem captured_backend (backend : RegexConfig.Backend) (inner : RegexConfig.InnerBackend) :
    capturedFactory.backend backend inner = some (MatchOrient.select backend inner) := by
  cases backend <;> cases inner <;> rfl

theorem captured_match_fields (selection : RegexConfig.Selection) (pattern subject : String) :
    capturedFactory.matchCall selection pattern subject =
      some ⟨MatchOrient.select selection.backend selection.inner, mode selection.orientation, pattern, subject⟩ := by
  simp only [Factory.matchCall, captured_backend, Option.bind_eq_bind, Option.bind_some]
  cases selection.orientation <;> rfl

/-- Inherited unary Match never calls the abstraction wrapper's inner engine. -/
theorem abstraction_inherits_nfa (inner : Engine) :
    capturedMethods.select (.abstraction inner) = .inheritedNfa := rfl

theorem method_implementation (backend : Backend) :
    (capturedMethods.select backend).implementation = RustPublicMembership.implementation backend := by
  cases backend with
  | native engine => cases engine <;> rfl
  | abstraction inner => rfl

theorem captured_worker (backend : RegexConfig.Backend) (inner : RegexConfig.InnerBackend) :
    (capturedFactory.backend backend inner).map (fun member => (capturedMethods.select member).implementation) =
      some (MatchOrient.worker backend) := by
  rw [captured_backend, Option.map_some, method_implementation, MatchOrient.selection]

def WorkerCalls.invoke (workers : WorkerCalls Config) (implementation : Implementation)
    (expr : Expr) (graph : Nfa) (subject : String) (config : Config) : Option RawResult :=
  match implementation with
  | .nfa => workers.nfa graph subject config
  | .derivative => workers.brzozowski expr subject config
  | .antimirov => workers.antimirov expr subject config

theorem captured_method_dispatch (workers : WorkerCalls Config) (backend : Backend) (expr : Expr)
    (graph : Nfa) (subject : String) (config : Config) :
    capturedMethods.dispatch workers backend expr graph subject config =
      workers.invoke (RustPublicMembership.implementation backend) expr graph subject config := by
  rw [← method_implementation]
  unfold MethodTable.dispatch
  cases capturedMethods.select backend with
  | inheritedNfa => rfl
  | overrides worker => cases worker <;> rfl

/-- The checked CLI selection and fresh orientation initialization feed the
exact dynamic worker callback. Each method owns its own clock and result. -/
def runConfigured (workers : WorkerCalls Config) (cloneLabel : CheckedSet → CheckedSet)
    (selection : RegexConfig.Selection) (pattern subject : String) (expr : Expr) (graph : Nfa)
    (config : Config) : Option (Option Unit × RawResult × List MatchRelG3Orientation.Cleanup) := do
  let call ← capturedFactory.matchCall selection pattern subject
  MatchRelG3Orientation.captured.run (forwardCalls cloneLabel (capturedMethods.dispatch workers))
    ⟨call.orientation, call.backend, none, expr, graph, call.subject, config⟩

theorem configured_match_dispatch (workers : WorkerCalls Config) {resources : Resources} {graph : Nfa}
    (wf : NfaWF resources graph) (cloneLabel : CheckedSet → CheckedSet)
    (cloneExact : ∀ label, cloneLabel label = label) (selection : RegexConfig.Selection)
    (pattern subject : String) (expr : Expr) (config : Config) :
    let m := mode selection.orientation
    runConfigured workers cloneLabel selection pattern subject expr graph config =
      (workers.invoke (MatchOrient.worker selection.backend) (orient m expr)
        (MatchArena.routedGraph graph m) (send m subject) config).map
        (fun raw => (none, receive m raw, if m = .reversed then [.subject, .graph, .expression] else [])) := by
  simp only [runConfigured, captured_match_fields, Option.bind_eq_bind, Option.bind_some]
  rw [MatchRelG3Orientation.captured_forward_dispatch wf cloneLabel cloneExact,
    captured_method_dispatch, MatchOrient.selection]
  have selectionEmpty : MatchOrient.nextSelection (mode selection.orientation) true (none : Option Unit) = none := by
    cases selection.orientation <;> rfl
  rw [selectionEmpty]

end RegexRel.MatchRelG3Dispatch
