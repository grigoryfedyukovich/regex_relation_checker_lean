module

public import RegexRel.MatchRelD4FirstStop

@[expose] public section

namespace RegexRel.MatchRelD4Terminal

open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources)
open RustPublicMembership (Implementation)
open RustPublicParsedMatch (sourceWord)
open RustResidualAlgebra (Reg)
open RustResidualMatch
open MatchOrient MatchReport
open MatchRelD4Exact (Exact routeProfile)
open MatchRelD4FirstStop (terminalIndex)

def routeTerminal (impl : Implementation) (residualWorker : impl ≠ .nfa) (mode : Mode)
    (source : Expr) (subject : String) (lim : Limits) : Nat :=
  let input := sourceWord (send mode subject)
  match impl with
  | .nfa => False.elim (residualWorker rfl)
  | .derivative =>
      MatchSource.residualPolls (run brzozowski lim (Reg.fromExpr (orient mode source)) input)
  | .antimirov =>
      MatchSource.residualPolls (run antimirov lim (RustAntimirovSearch.sourceForm (orient mode source)) input)

private theorem terminal_model {K : Type} [DecidableEq K] (m : Model K) (start : K)
    (mode : Mode) (lim : Limits) (subject : String) (ms : Nat) :
    let out := run m lim start (sourceWord (send mode subject))
    let raw := receive mode (MatchOrient.residual m start lim (send mode subject) ms)
    terminalIndex raw = MatchSource.residualPolls out ∧ raw.analysis = ms := by
  dsimp only [MatchOrient.residual, residualRaw]
  rw [receive_emit]
  unfold MatchSource.residualPolls
  cases (run m lim start (sourceWord (send mode subject))).stop with
  | decided answer => cases answer <;> exact ⟨rfl, rfl⟩
  | timeout | stateLimit | invalidStorage => exact ⟨rfl, rfl⟩

/-- The elapsed read comes after the last poll. Orientation preserves the
chosen read index and the supplied elapsed measurement on the raw result. -/
theorem invoke_terminal {rs : Resources} {g : Nfa} {source : Expr} {impl : Implementation}
    (residualWorker : impl ≠ .nfa) {mode : Mode} {lim : Limits} {subject : String} {ms : Nat}
    {raw : RawResult} (ran : MatchArena.invoke rs g source impl mode lim subject ms = some raw) :
    terminalIndex raw = routeTerminal impl residualWorker mode source subject lim ∧
      raw.analysis = ms := by
  cases impl with
  | nfa => exact False.elim (residualWorker rfl)
  | derivative =>
      unfold MatchArena.invoke at ran
      obtain rfl := Option.some.inj ran
      exact terminal_model brzozowski (Reg.fromExpr (orient mode source)) mode lim subject ms
  | antimirov =>
      unfold MatchArena.invoke at ran
      obtain rfl := Option.some.inj ran
      exact terminal_model antimirov (RustAntimirovSearch.sourceForm (orient mode source)) mode lim subject ms

/-- Sample the terminal time explicitly, without adding the terminal read to
the fit predicate used for deciding the result. -/
theorem timed_residual_invoke_exact (rs : Resources) (g : Nfa) (source : Expr)
    (impl : Implementation) (residualWorker : impl ≠ .nfa) (mode : Mode)
    (subject : String) (samples : MatchSource.Samples) (cap deadline : Nat) :
    let lim := MatchSource.limits cap deadline samples
    let ms := MatchSource.clock samples (routeTerminal impl residualWorker mode source subject lim)
    ∃ raw, MatchArena.invoke rs g source impl mode lim subject ms = some raw ∧
      raw.analysis = MatchSource.clock samples (terminalIndex raw) ∧
      Exact source subject raw (routeProfile impl residualWorker mode source subject) lim := by
  dsimp only
  obtain ⟨raw, ran, exactResult⟩ :=
    MatchRelD4Exact.oriented_residual_exact rs g source impl residualWorker mode
      (MatchSource.limits cap deadline samples) subject
      (MatchSource.clock samples (routeTerminal impl residualWorker mode source subject
        (MatchSource.limits cap deadline samples)))
  obtain ⟨readAt, elapsed⟩ := invoke_terminal residualWorker ran
  exact ⟨raw, ran, elapsed.trans (congrArg (MatchSource.clock samples) readAt.symm), exactResult⟩

end RegexRel.MatchRelD4Terminal
