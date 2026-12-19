module

public import RegexRel.MatchRelD3MirAntimirovWalk
public import RegexRel.MatchRelA3Counters

@[expose] public section
namespace RegexRel.MatchRelD3MirAntimirov

open MatchSource (Samples clock limits residualPolls)
open RustResidualMatch
open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources)
open RustAntimirovSearch (sourceForm)
open MatchRelD3MemoWalk (antimirovMemo TermKey)
open RustPublicParsedMatch (sourceWord)
open MatchOrient (Mode send orient receive residualRaw)
open MatchReport (RawResult)

theorem captured_run_exact (hash : TermKey → UInt64) (expr : Expr)
    (input : String) (cfg : Config) (samples : Samples)
    (width : (sourceWord input).length ≤ cfg.wordMax) :
    let report := run antimirov (limits cfg.cap cfg.deadline samples) (sourceForm expr) (sourceWord input)
    ∃ memo, runWorker captured hash expr input cfg samples =
      .ok ⟨report,memo,residualPolls report⟩ ∧ (antimirovMemo hash).Valid memo := by
  let s := seed (sourceForm expr)
  have initialGood : Good antimirov s := by simp [Good,s,seed]
  have read : keyAt s s.current = some (sourceForm expr) := rfl
  have valid : (antimirovMemo hash).Valid [] := by
    intro entry present
    cases present
  have room : s.generated + (sourceWord input).length ≤ cfg.wordMax := by
    simpa only [s,seed,Nat.zero_add] using width
  exact captured_walk_exact antimirov (antimirovMemo hash) cfg samples (sourceWord input)
    s [] (sourceForm expr) initialGood read valid room

theorem captured_raw_exact {K : Type} (input : String) (ms : Nat) (report : Report K) :
    packRaw captured input ms report = residualRaw input ms report := by
  unfold packRaw residualRaw
  cases report.stop with
  | decided answer => cases answer <;> rfl
  | timeout | stateLimit | invalidStorage => rfl

theorem captured_match_input_exact (hash : TermKey → UInt64)
    (expr : Expr) (g : Nfa) (input : String) (cfg : Config) (samples : Samples)
    (width : (sourceWord input).length ≤ cfg.wordMax) :
    let report := run antimirov (limits cfg.cap cfg.deadline samples) (sourceForm expr) (sourceWord input)
    matchInput captured hash () expr g input cfg samples =
      .ok (residualRaw input (clock samples (residualPolls report)) report) := by
  obtain ⟨memo,runCaptured,_⟩ := captured_run_exact hash expr input cfg samples width
  unfold matchInput worker
  rw [runCaptured]
  exact congrArg Except.ok (captured_raw_exact _ _ _)

/-- The checked worker and facade consume the exact oriented AST and
subject supplied by the wrapper. Receiving the result uses the existing
orientation model. -/
theorem captured_oriented_invoke (hash : TermKey → UInt64) (rs : Resources) (g : Nfa)
    (expr : Expr) (mode : Mode) (subject : String) (cfg : Config) (samples : Samples)
    (width : subject.length ≤ cfg.wordMax) :
    let lim := limits cfg.cap cfg.deadline samples
    let terminal := MatchRelD4Terminal.routeTerminal .antimirov (by decide) mode expr subject lim
    let ms := clock samples terminal
    (matchInput captured hash () (orient mode expr) g (send mode subject) cfg samples).toOption.map
        (receive mode) =
      MatchArena.invoke rs g expr .antimirov mode lim subject ms := by
  have routedWidth : (sourceWord (send mode subject)).length ≤ cfg.wordMax := by
    rw [MatchOrient.send_length]; exact width
  dsimp only
  rw [captured_match_input_exact hash (orient mode expr) g (send mode subject) cfg samples routedWidth]
  rfl

/-- The validated worker bodies obtain the existing D4 exact oriented
resource, membership and public-result guarantees. -/
theorem captured_oriented_resource (hash : TermKey → UInt64) (rs : Resources) (g : Nfa)
    (expr : Expr) (mode : Mode) (subject : String) (cfg : Config) (samples : Samples)
    (width : subject.length ≤ cfg.wordMax) :
    let lim := limits cfg.cap cfg.deadline samples
    ∃ raw, (matchInput captured hash () (orient mode expr) g (send mode subject) cfg samples).toOption.map
        (receive mode) = some raw ∧
      raw.analysis = clock samples (MatchRelD4FirstStop.terminalIndex raw) ∧
      MatchRelD4Exact.Exact expr subject raw
        (MatchRelD4Exact.routeProfile .antimirov (by decide) mode expr subject) lim ∧
      AnalysisFirstStop.Earliest cfg.cap cfg.deadline 0
        (MatchRelD4FirstStop.routeTests .antimirov (by decide) mode expr subject lim)
        (MatchRelD4FirstStop.rawCursor raw) (MatchRelD4FirstStop.codeOutcome raw.code) := by
  obtain ⟨raw,ran,elapsed,exactResult⟩ := MatchRelD4Terminal.timed_residual_invoke_exact
    rs g expr .antimirov (by decide) mode subject samples cfg.cap cfg.deadline
  exact ⟨raw,(captured_oriented_invoke hash rs g expr mode subject cfg samples width).trans ran,
    elapsed,exactResult,MatchRelD4FirstStop.raw_earliest_stop (by decide) ran⟩

theorem scalar_width_of_addressable_input (subject : String) (bytes : subject.utf8ByteSize < 2^64) :
    subject.length ≤ 2^64 - 1 := by
  have scalars := MatchRelA3Counters.scalar_count_le_utf8_bytes subject
  change (sourceWord subject).length ≤ subject.utf8ByteSize at scalars
  rw [MatchSubjectIdentity.source_length] at scalars
  omega

end RegexRel.MatchRelD3MirAntimirov
