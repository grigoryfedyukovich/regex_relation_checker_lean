module

public import RegexRel.MatchConfig
public import RegexRel.RustNfaMatch

@[expose] public section
namespace RegexRel.MatchRelB1

open RegexConfig
open MatchConfig (Files Checked input check check_ok effective)
open RustNfaArena (Nfa)
open RustSearchExpand (ObservationSupply)

theorem validated_zero_timeout (wordMax : Nat) (files : Files) (flags : Overrides)
    (raw : Config) (loaded : loadRaw wordMax (input files) = .ok raw)
    (exitOK : 1 ≤ (applyOverrides raw flags).ciExitCode ∧ (applyOverrides raw flags).ciExitCode ≤ 255)
    (states : 0 < (applyOverrides raw flags).maxProductStates)
    (repetitions : 0 < (applyOverrides raw flags).maxRepeat)
    (zero : (applyOverrides raw flags).timeoutMs = 0) :
    effective wordMax files flags = .error .timeout := by
  simp [effective, resolve, loaded, bind, Except.bind, validate, exitOK,
    Nat.ne_of_gt states, Nat.ne_of_gt repetitions, zero]

theorem raw_zero_timeout (graph : Nfa) (slots cap : Nat) (clock : ObservationSupply)
    (start : List Nat) (started : RustNfaStep.startSubset graph slots = some start) :
    RustNfaMatch.run graph slots cap 0 clock [] =
      (RustNfaSubset.accepting graph start).map (RustNfaMatch.finish (RustNfaMatch.initial start)) ∧
    ∀ first tail, RustNfaMatch.run graph slots cap 0 clock (first :: tail) =
      some (RustNfaMatch.expired (RustNfaMatch.initial start)) := by
  constructor
  · simp [RustNfaMatch.run, started, RustNfaMatch.loop, RustNfaMatch.initial]
  · intro first tail
    simp [RustNfaMatch.run, started, RustNfaMatch.loop, RustNfaMatch.initial]

end RegexRel.MatchRelB1
