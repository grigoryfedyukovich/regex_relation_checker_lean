module

public import RegexRel.MatchConfig
public import RegexRel.RustCharsetAlphabet

@[expose] public section
namespace RegexRel.MatchRelB1

open RegexConfig
open MatchConfig (Files Checked check check_ok effective input)

theorem overridden_policy (wordMax : Nat) (files : Files) (flags : Overrides)
    (raw : Config) (config : Checked) (loaded : loadRaw wordMax (input files) = .ok raw)
    (checked : check wordMax files flags = .ok config) :
    let policy := sourceProfile wordMax config.val
    policy.alphabet = flags.alphabet.getD raw.alphabet ∧
      policy.dotMatchesNewline = flags.dotMatchesNewline.getD raw.dotMatchesNewline ∧
      policy.maxRepeat = flags.maxRepeat.getD raw.maxRepeat ∧
      policy.wordMax = wordMax ∧
      ∀ scalar,
        RustIntervals.test (RustCharsetAlphabet.dotIntervals policy.alphabet policy.dotMatchesNewline) scalar =
          (dot (flags.dotMatchesNewline.getD raw.dotMatchesNewline)).test
            (flags.alphabet.getD raw.alphabet) scalar := by
  have found := (check_ok ..).mp checked
  obtain ⟨alphabet, _, _, repetitions, newline, _⟩ :=
    override_precedence wordMax (input files) flags raw config.val loaded found
  refine ⟨alphabet, newline, repetitions, rfl, ?_⟩
  intro scalar
  change RustIntervals.test
      (RustCharsetAlphabet.dotIntervals config.val.alphabet config.val.dotMatchesNewline) scalar = _
  rw [alphabet, newline]
  exact (RustCharsetAlphabet.dot_contract _ _).2.2 scalar

end RegexRel.MatchRelB1
