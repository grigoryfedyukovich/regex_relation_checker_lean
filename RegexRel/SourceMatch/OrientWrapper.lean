module

public import RegexRel.SourceMatch.OrientMetadata
public import RegexRel.SourceMatch.OrientSpace

/-!
The wrapper retains the incoming references for report generation and
independent replay. The fields below describe live operands at the method
call. The record is an observation, not an extra allocation in the worker.
-/

@[expose] public section

namespace RegexRel.SourceMatch.Orient

open RustNfaArena (Nfa Resources NfaWF)
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
open RustPublicRoutes (Backend)
open MatchRelG3Dispatch (WorkerCalls runConfigured capturedFactory capturedMethods
  captured_match_fields captured_method_dispatch configured_match_dispatch)
open MatchRelG3Orientation (captured Cleanup forwardCalls captured_forward_dispatch)
open MatchRelC1ReverseSeed (cloneLabel clone_label_exact pinnedInitial routed routed_capture_exact)
open MatchRelC1MirReverseCaptured (reversed)
open MatchOrient (send Mode mode select worker orient receive nextSelection backwards)
open MatchArena (routedGraph)
open MatchCLI (Request)
open MatchReport (RawResult)
open RegexConfig (Selection)

structure Frame where
  object : Backend
  direction : Mode
  expr : Expr
  graph : Nfa
  subject : String
  original : Nfa
  input : String
  config : Request

def prepare (sel : Selection) (tree : Parsed) (g : Nfa) (s : String) (q : Request) :
    Option Frame := do
  let obj ← capturedFactory.matchCall sel q.pattern s
  match captured.route obj.orientation with
  | .original =>
    return ⟨obj.backend, obj.orientation, tree.expr, g, obj.subject, g, obj.subject, q⟩
  | .reversed =>
    let expr := captured.expression.reverse tree.expr
    let graph ← pinnedInitial.execute reversed g
    let subject := captured.reverseText obj.subject
    return ⟨obj.backend, obj.orientation, expr, graph, subject, g, obj.subject, q⟩

def frame (sel : Selection) (tree : Parsed) (g : Nfa) (s : String) (q : Request) : Frame :=
  let m := mode sel.orientation
  ⟨select sel.backend sel.inner, m, orient m tree.expr, routedGraph g m, send m s, g, s, q⟩

def Frame.invoke (f : Frame) (w : WorkerCalls Request) : Option RawResult :=
  capturedMethods.dispatch w f.object f.expr f.graph f.subject f.config

def drops (m : Mode) : List Cleanup :=
  if m = .reversed then [.subject,.graph,.expression] else []

/-- Replacing the initialized vector by its verified seed image is valid
also for ill-formed graphs, where some writes can fail. -/
theorem initialized :
    pinnedInitial.execute reversed = reversed.run cloneLabel := by
  funext g
  rw [MatchRelC1ReverseSeed.SeededReverse.execute, MatchRelC1MirReverse.Control.run,
    MatchRelC1ReverseSeed.pinned_initial_exact]

/-- This equation follows the wrapper's evaluation order. In particular
the transpose may fail before a residual method that ignores its graph. -/
theorem prepare_then_invoke (w : WorkerCalls Request) (sel : Selection) (tree : Parsed)
    (g : Nfa) (s : String) (q : Request) :
    runConfigured w cloneLabel sel q.pattern s tree.expr g q =
    (do
      let f ← prepare sel tree g s q
      let r ← f.invoke w
      return (none, receive f.direction r, drops f.direction)) := by
  simp only [runConfigured, prepare, captured_match_fields, Option.bind_eq_bind,
    Option.bind_some, initialized]
  cases sel.orientation with
  | forward | auto => rfl
  | reversed =>
    simp only [MatchRelG3Orientation.Image.run, forwardCalls,
      MatchRelG3Orientation.captured_reset, Option.bind_eq_bind, Option.bind_some,
      MatchRelG3Orientation.captured_witness some (fun _ => rfl)]
    cases reversed.run cloneLabel g <;> rfl

theorem prepare_exact {rs : Resources} (sel : Selection) (tree : Parsed)
    (g : Nfa) (s : String) (q : Request) (wf : NfaWF rs g) :
    prepare sel tree g s q = some (frame sel tree g s q) := by
  simp only [frame, prepare, captured_match_fields, Option.bind_eq_bind, Option.bind_some]
  cases sel.orientation with
  | forward | auto => rfl
  | reversed =>
    rw [MatchRelC1ReverseSeed.reverse_seed_mirror wf,
      MatchRelG3Orientation.captured_expression]
    rfl

theorem frame_invoke (w : WorkerCalls Request) (sel : Selection) (tree : Parsed)
    (g : Nfa) (s : String) (q : Request) :
    let m := mode sel.orientation
    (frame sel tree g s q).invoke w =
      w.invoke (worker sel.backend) (orient m tree.expr) (routedGraph g m) (send m s) q := by
  simp only [Frame.invoke, frame, captured_method_dispatch, MatchOrient.selection]

/-- This arbitrary prior cell distinguishes Auto clearing from an
initially empty cell. Only Auto borrows the selection mutably for Match. -/
theorem wrapper_state {A : Type} (prior : Option A) (w : WorkerCalls Request)
    {rs : Resources} (sel : Selection) (tree : Parsed) (g : Nfa) (s : String) (q : Request)
    (wf : NfaWF rs g) :
    let m := mode sel.orientation
    captured.run (forwardCalls cloneLabel (capturedMethods.dispatch w))
      ⟨m, select sel.backend sel.inner, prior, tree.expr, g, s, q⟩ =
      ((frame sel tree g s q).invoke w).map
        (fun raw => (if m = .auto then none else prior, receive m raw, drops m)) := by
  dsimp only [frame]
  rw [captured_forward_dispatch wf cloneLabel clone_label_exact]
  cases sel.orientation <;> rfl

theorem result {rs : Resources} (w : WorkerCalls Request) (sel : Selection)
    (tree : Parsed) (g : Nfa) (s : String) (q : Request) (wf : NfaWF rs g)
    (out : RawResult) :
    dispatch w sel tree g s q = some out ↔
      ∃ raw, (frame sel tree g s q).invoke w = some raw ∧
        out = {raw with witness := raw.witness.map (send (mode sel.orientation))} ∧
        (out.witness = some s ↔ raw.witness = some (send (mode sel.orientation) s)) ∧
        (MatchReport.chosen out = some ⟨s,"in_language",s.length⟩ ↔
          raw.code = .found ∧ raw.witness = some (send (mode sel.orientation) s)) := by
  rw [dispatch_exact _ _ _ _ _ _ wf, ← frame_invoke, Option.map_eq_some_iff]
  constructor
  · rintro ⟨raw, returned, rfl⟩
    exact ⟨raw, returned, MatchOrient.receive_payload .., MatchOrient.received ..,
      MatchOrient.recovered ..⟩
  · rintro ⟨raw, returned, eq, _⟩
    exact ⟨raw, returned, (MatchOrient.receive_payload ..).trans eq.symm⟩

/-- The worker equivalence classes are coarser than report equivalence.
No comparison of costs across different directions is used here. -/
theorem dispatch_alias {rs : Resources} (w : WorkerCalls Request) (a b : Selection)
    (tree : Parsed) (g : Nfa) (s : String) (q : Request) (wf : NfaWF rs g)
    (same : worker a.backend = worker b.backend)
    (direction : backwards (mode a.orientation) = backwards (mode b.orientation)) :
    dispatch w a tree g s q = dispatch w b tree g s q := by
  rw [dispatch_exact _ _ _ _ _ _ wf, dispatch_exact _ b _ _ _ _ wf, same]
  revert direction
  cases a.orientation <;> cases b.orientation <;> intro direction <;> first | rfl | contradiction

end RegexRel.SourceMatch.Orient
