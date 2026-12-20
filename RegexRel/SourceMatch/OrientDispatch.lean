module

public import RegexRel.MatchRelG3CliInnerAliases
public import RegexRel.MatchRelG3OrientedAnchorErasure
public import RegexRel.MatchRelC1ReverseSeedRefine

@[expose] public section

namespace RegexRel.SourceMatch.Orient

open RegexConfig (Selection InnerBackend)
open RustParserRecursive (Parsed)
open RustNfaArena (Resources Nfa NfaWF)
open RustPublicMembership (Implementation)
open MatchRelG3Dispatch (WorkerCalls runConfigured configured_match_dispatch)
open MatchRelG3Measured (Hashes choose)
open MatchRelG3Execution (methods)
open MatchRelC1ReverseSeed (cloneLabel clone_label_exact routedWF)
open MatchOrient (mode orient send receive worker)
open MatchArena (routedGraph)
open MatchCLI (Request)
open MatchReport (RawResult)
open MatchSource (Samples)

/-- Enter the captured factory, wrapper and dynamic method with the parser's
actual operand, including its anchors. Project only after the call returns. -/
def dispatch (w : WorkerCalls Request) (sel : Selection) (tree : Parsed) (g : Nfa)
    (s : String) (q : Request) : Option RawResult :=
  (runConfigured w cloneLabel sel q.pattern s tree.expr g q).map (·.2.1)

theorem dispatch_exact (w : WorkerCalls Request) {rs : Resources} (sel : Selection)
    (tree : Parsed) (g : Nfa) (s : String) (q : Request) (wf : NfaWF rs g) :
    let m := mode sel.orientation
    dispatch w sel tree g s q =
      (w.invoke (worker sel.backend) (orient m tree.expr) (routedGraph g m)
        (send m s) q).map (receive m) := by
  simp only [dispatch, configured_match_dispatch w wf cloneLabel clone_label_exact,
    Option.map_map, Function.comp_def]

theorem dispatch_inner (w : WorkerCalls Request) (sel : Selection) (other : InnerBackend)
    (tree : Parsed) (g : Nfa) (s : String) (q : Request) :
    dispatch w {sel with inner := other} tree g s q = dispatch w sel tree g s q := by
  unfold dispatch
  rw [MatchRelG3CliInnerAliases.configured_inner]

theorem length_send (m : MatchOrient.Mode) (s : String) :
    (send m s).length = s.length := by
  simpa only [RustPublicParsedMatch.sourceWord, List.length_map, String.length_toList]
    using MatchOrient.send_length m s

theorem dispatch_congr (ws vs : WorkerCalls Request) (rs : Resources) (sel : Selection)
    (tree : Parsed) (g : Nfa) (s : String) (q : Request) (wf : NfaWF rs g)
    (len : s.length < 2^64)
    (agree : ∀ k, NfaWF rs k → k.states.length ≤ rs.stateSlots → ∀ s' : String, s'.length < 2^64 →
      ws.nfa k s' q = vs.nfa k s' q)
    (brzo : ws.brzozowski = vs.brzozowski) (anti : ws.antimirov = vs.antimirov) :
    dispatch ws sel tree g s q = dispatch vs sel tree g s q := by
  rw [dispatch_exact ws sel tree g s q wf, dispatch_exact vs sel tree g s q wf]
  have valid := routedWF wf (mode sel.orientation)
  have fits : (send (mode sel.orientation) s).length < 2^64 := by rw [length_send]; exact len
  cases worker sel.backend <;>
    simp only [WorkerCalls.invoke, agree _ valid valid.stateSlots _ fits, brzo, anti]

/-- The two residual entries read different initial keys. Both are insensitive
to anchor erasure after orientation. NFA only reads the graph. -/
theorem invoke_anchor (h : Hashes) (rs : Resources) (samples : Samples) (method : Implementation)
    (m : MatchOrient.Mode) (e : RustAstAdapter.Expr) (g : Nfa) (s : String) (q : Request) :
    (methods h rs samples).invoke method (orient m (RustParserAnchors.eraseAnchors e)) g s q =
      (methods h rs samples).invoke method (orient m e) g s q := by
  have same := MatchRelG3OrientedAnchorErasure.oriented_initial_anchor_erasure m e
  cases method with
  | nfa => rfl
  | derivative =>
    simp only [WorkerCalls.invoke, methods, MatchRelG3Recursive.methods, MatchRelG3Workers.workers,
      MatchRelD2MirBackend.worker, same.1]
  | antimirov =>
    simp only [WorkerCalls.invoke, methods, MatchRelG3Execution.partials, same.2]

theorem dispatch_eq (h : Hashes) (rs : Resources) (samples : Samples) (sel : Selection)
    (tree : Parsed) (g : Nfa) (s : String) (q : Request) (wf : NfaWF rs g) :
    dispatch (methods h rs samples) sel tree g s q =
      choose (methods h rs samples) sel tree g s q := by
  rw [dispatch_exact _ sel tree g s q wf]
  simp only [choose, configured_match_dispatch _ wf id (fun _ => rfl), Option.map_map,
    Function.comp_def, invoke_anchor]

end RegexRel.SourceMatch.Orient
