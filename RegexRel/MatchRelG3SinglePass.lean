module

public import RegexRel.MatchRelG3Analyzed

@[expose] public section
namespace RegexRel.MatchRelG3SinglePass

open RustAstAdapter (Expr)
open RustNfaArena (Resources Nfa NfaWF)
open RustPublicMembership (Implementation)
open RustPublicParsedMatch (sourceWord)
open RustResidualAlgebra (Reg)
open RustResidualMatch (brzozowski antimirov)
open MatchOrient (Mode orient send receive nfaRaw residualRaw)
open MatchReport (RawResult)
open MatchSource (Samples clock limits residualPolls)
open MatchRelG1 (terminalPoll)

/-- Each arm runs exactly one worker. The terminal clock index is read
from the execution, never from a target observation or a caller's guess. -/
def forward (rs : Resources) (samples : Samples) (impl : Implementation)
    (e : Expr) (g : Nfa) (s : String) (cap deadline : Nat) : Option RawResult :=
  let input := sourceWord s
  let lim := limits cap deadline samples
  match impl with
  | .nfa =>
    (RustNfaMatch.run g rs.stateSlots cap deadline (clock samples) input).map fun report =>
      nfaRaw s (clock samples report.polls) report
  | .derivative =>
    let report := RustResidualMatch.run brzozowski lim (Reg.fromExpr e) input
    some (residualRaw s (clock samples (residualPolls report)) report)
  | .antimirov =>
    let report := RustResidualMatch.run antimirov lim (RustAntimirovSearch.sourceForm e) input
    some (residualRaw s (clock samples (residualPolls report)) report)

def oriented (rs : Resources) (samples : Samples) (impl : Implementation) (mode : Mode)
    (e : Expr) (g : Nfa) (s : String) (cap deadline : Nat) : Option RawResult :=
  (forward rs samples impl (orient mode e) (MatchArena.routedGraph g mode)
    (send mode s) cap deadline).map (receive mode)

variable {rs : Resources} {samples : Samples} {impl : Implementation} {mode : Mode}
  {e : Expr} {g : Nfa} {s : String} {cap deadline terminal : Nat}

theorem terminal_from_worker (wf : NfaWF rs g) (samples : Samples) (impl : Implementation)
    (mode : Mode) (e : Expr) (s : String) (cap deadline : Nat) :
    oriented rs samples impl mode e g s cap deadline =
    (terminalPoll impl rs g e mode s cap deadline samples).bind fun k =>
      MatchArena.invoke rs g e impl mode (limits cap deadline samples) s (clock samples k) := by
  cases impl with
  | derivative => rfl
  | antimirov => rfl
  | nfa =>
    rw [terminalPoll, MatchRelC4.oriented_run_eq_list wf]
    change ((MatchArena.nfaScan rs g mode (limits cap deadline samples) s).map
        (fun r => nfaRaw (send mode s) (clock samples r.polls) r)).map (receive mode) =
      ((MatchArena.nfaScan rs g mode (limits cap deadline samples) s).map RustNfaMatch.Report.polls).bind
        (fun k => (MatchArena.nfaScan rs g mode (limits cap deadline samples) s).map
          (fun r => receive mode (nfaRaw (send mode s) (clock samples k) r)))
    cases MatchArena.nfaScan rs g mode (limits cap deadline samples) s <;> rfl

theorem terminal_selected (wf : NfaWF rs g)
    (sample : terminalPoll impl rs g e mode s cap deadline samples = some terminal) :
    oriented rs samples impl mode e g s cap deadline =
      MatchArena.invoke rs g e impl mode (limits cap deadline samples) s (clock samples terminal) := by
  rw [terminal_from_worker wf, sample]
  rfl

open MatchRelG3Domain (Certified Receipt)
open MatchConfig (Job request)
open RustParserAnchors (eraseAnchors)
open MatchOrient (Run worker)

theorem certified_run {ext : RegexConfig.Error → String} {j : Job} {sel : RegexConfig.Selection}
    {u : Run} {r : Receipt} (h : Certified ext j sel u samples r) :
    oriented j.rs samples (worker sel.backend) (MatchOrient.mode sel.orientation)
      (eraseAnchors r.analysis.tree.expr) r.analysis.graph j.subject
      (request j r.config).cap (request j r.config).deadline = some r.analysis.raw := by
  obtain ⟨ready,_⟩ := h.2.1.compiled
  exact (terminal_selected (MatchArena.built ready.1).1 h.2.1.route.sampled).trans h.2.1.route.rawRun

end RegexRel.MatchRelG3SinglePass
