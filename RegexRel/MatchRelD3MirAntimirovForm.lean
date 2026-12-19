module

public import RegexRel.MatchRelD3MirAntimirovRefine
public import RegexRel.MatchRelD3MirFormRefinement

@[expose] public section
namespace RegexRel.MatchRelD3MirAntimirov

open MatchSource (Samples clock limits residualPolls)
open RustResidualMatch (antimirov seed run keyAt)
open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources)
open RustAntimirovSearch (NormalForm sourceForm)
open MatchRelD3MemoWalk (TermKey FormMemo)
open MatchRelD3MirForm (capturedMemo)
open RustPublicParsedMatch (sourceWord)
open MatchOrient (Mode orient send receive residualRaw)
open MatchReport (RawResult)

/-- Use the separately decoded `partial_der_form` artifact for the miss
case inside the timed worker, threaded through the actual private memo. -/
def runWithForm (hash : TermKey → UInt64) (expr : Expr) (input : String)
    (cfg : Config) (samples : Samples) : Except Fault (Result NormalForm FormMemo) :=
  walkImage antimirov (capturedMemo hash) captured cfg samples (sourceWord input)
    (seed (sourceForm expr)) [] 0

theorem runWithForm_exact (hash : TermKey → UInt64) (expr : Expr) (input : String)
    (cfg : Config) (samples : Samples) (width : (sourceWord input).length ≤ cfg.wordMax) :
    let report := run antimirov (limits cfg.cap cfg.deadline samples) (sourceForm expr) (sourceWord input)
    ∃ memo, runWithForm hash expr input cfg samples =
      .ok ⟨report,memo,residualPolls report⟩ ∧ (capturedMemo hash).Valid memo := by
  have valid : (capturedMemo hash).Valid [] := by intro entry present; cases present
  have room : (seed (sourceForm expr)).generated + (sourceWord input).length ≤ cfg.wordMax := by
    simpa only [seed,Nat.zero_add] using width
  exact captured_walk_exact antimirov (capturedMemo hash) cfg samples (sourceWord input)
    (seed (sourceForm expr)) [] (sourceForm expr) (RustResidualMatch.start_good _ _) rfl valid room

def matchInputWithForm (hash : TermKey → UInt64) (_backend : Unit)
    (expr : Expr) (_graph : Nfa) (input : String) (cfg : Config) (samples : Samples) :
    Except Fault RawResult :=
  (runWithForm hash expr input cfg samples).map fun out =>
    packRaw captured input (clock samples out.polls) out.report

theorem form_facade_exact (hash : TermKey → UInt64) (expr : Expr) (graph : Nfa) (input : String)
    (cfg : Config) (samples : Samples) (width : (sourceWord input).length ≤ cfg.wordMax) :
    matchInputWithForm hash () expr graph input cfg samples =
      matchInput captured hash () expr graph input cfg samples := by
  obtain ⟨memo,ran,_⟩ := runWithForm_exact hash expr input cfg samples width
  unfold matchInputWithForm
  rw [ran, captured_match_input_exact hash expr graph input cfg samples width]
  exact congrArg Except.ok (captured_raw_exact _ _ _)

/-- The composed worker and data-structure artifacts give the same oriented
invocation as the timed residual model. -/
theorem form_facade_oriented_invoke (hash : TermKey → UInt64) (rs : Resources) (g : Nfa)
    (expr : Expr) (mode : Mode) (subject : String) (cfg : Config) (samples : Samples)
    (width : subject.length ≤ cfg.wordMax) :
    let lim := limits cfg.cap cfg.deadline samples
    let terminal := MatchRelD4Terminal.routeTerminal .antimirov (by decide) mode expr subject lim
    let ms := clock samples terminal
    (matchInputWithForm hash () (orient mode expr) g (send mode subject) cfg samples).toOption.map
        (receive mode) =
      MatchArena.invoke rs g expr .antimirov mode lim subject ms := by
  have orientedWidth : (sourceWord (send mode subject)).length ≤ cfg.wordMax := by
    rw [MatchOrient.send_length]; exact width
  dsimp only
  rw [form_facade_exact hash (orient mode expr) g (send mode subject) cfg samples orientedWidth]
  exact captured_oriented_invoke hash rs g expr mode subject cfg samples width

end RegexRel.MatchRelD3MirAntimirov
