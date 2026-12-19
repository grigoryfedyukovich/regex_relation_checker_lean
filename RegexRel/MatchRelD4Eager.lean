module

public import RegexRel.MatchRelD4Exact
public import RegexRel.MatchRelC1

@[expose] public section

namespace RegexRel.MatchRelD4Eager

open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources NfaWF)
open RustPublicMembership (Implementation)
open RustSearchMachine (eNfa)
open MatchOrient
open MatchArena (invoke routedGraph original mirror_wf)
open MatchRelD4Exact (Exact routeProfile)

/-- The reversed wrapper prepares the graph before entering either residual
worker, even though those workers consume only the expression and subject. -/
def prepareGraph (mode : Mode) (g : Nfa) : Option Nfa :=
  match mode with
  | .reversed => MatchSource.reverseArray g
  | .auto | .forward => some g

theorem prepare_graph_exact {rs : Resources} {g : Nfa} (wf : NfaWF rs g) (mode : Mode) :
    prepareGraph mode g = some (routedGraph g mode) := by
  cases mode with
  | auto | forward => rfl
  | reversed => exact (MatchRelC1.array_eq_mirror wf).1

theorem routedWF {rs : Resources} {g : Nfa} (wf : NfaWF rs g) (mode : Mode) :
    NfaWF rs (routedGraph g mode) :=
  match mode with
  | .auto | .forward => wf
  | .reversed => mirror_wf wf

theorem oriented_graph_coherent {rs : Resources} {g : Nfa} (wf : NfaWF rs g) (mode : Mode)
    (source : Expr) (linked : (eNfa g (original wf)).accepts = source.denote) :
    (eNfa (routedGraph g mode) (original (routedWF wf mode))).accepts = (orient mode source).denote := by
  cases mode with
  | auto | forward => exact linked
  | reversed =>
      change (eNfa (MatchArena.mirror g) (original (mirror_wf wf))).accepts =
        (RustOrientation.SourceReversal.reverseExpr source).denote
      rw [RustOrientation.SourceReversal.denotes_reverse]
      ext word
      rw [MatchArena.mirror_language wf, linked]
      rfl

/-- Make eager setup explicit and dispatch the prepared inputs in forward
mode, so the expression, graph and subject have each been routed once. -/
def eagerInvoke (rs : Resources) (g : Nfa) (source : Expr) (impl : Implementation)
    (mode : Mode) (lim : Limits) (subject : String) (ms : Nat) : Option MatchReport.RawResult := do
  let graph ← prepareGraph mode g
  let raw ← invoke rs graph (orient mode source) impl .forward lim (send mode subject) ms
  pure (receive mode raw)

theorem eager_residual_invoke_eq {rs : Resources} {g : Nfa} (wf : NfaWF rs g) (source : Expr)
    (impl : Implementation) (residualWorker : impl ≠ .nfa) (mode : Mode)
    (lim : Limits) (subject : String) (ms : Nat) :
    eagerInvoke rs g source impl mode lim subject ms = invoke rs g source impl mode lim subject ms := by
  rw [eagerInvoke, prepare_graph_exact wf mode]
  cases impl with
  | nfa => exact False.elim (residualWorker rfl)
  | derivative | antimirov => rfl

theorem eager_residual_exact {rs : Resources} {g : Nfa} (wf : NfaWF rs g) (source : Expr)
    (impl : Implementation) (residualWorker : impl ≠ .nfa) (mode : Mode)
    (lim : Limits) (subject : String) (ms : Nat) :
    ∃ raw, eagerInvoke rs g source impl mode lim subject ms = some raw ∧
      Exact source subject raw (routeProfile impl residualWorker mode source subject) lim := by
  rw [eager_residual_invoke_eq wf source impl residualWorker]
  exact MatchRelD4Exact.oriented_residual_exact rs g source impl residualWorker mode lim subject ms

end RegexRel.MatchRelD4Eager
