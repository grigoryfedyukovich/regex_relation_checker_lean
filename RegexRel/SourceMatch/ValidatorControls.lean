module

public import RegexRel.SourceMatch.Validator

@[expose] public section
namespace RegexRel.SourceMatch.Validator

open MatchRelA4.Controls (cycle)
open MatchRelA4Matches (execute ignoredEmptyBranch)
open RustPublicParsedMatch (sourceWord)

/-- The control mutation has the same bit but takes the other return arm
and visits a second scalar. The byte loop stops after one ASCII byte. -/
theorem dead_mutation :
    let m := MatchRelA4Linked.methods
    traced m cycle 2 "a雪" = some ⟨⟨.emptied, 1⟩, [some (RustDebugChar.ofChar 'a')], 1⟩ ∧
    execute ignoredEmptyBranch m cycle 2 (sourceWord "a雪") =
      some ⟨false, .acceptance, 2⟩ := by
  decide +kernel

/-- A negative final test on empty input, a positive multibyte final
test and a last-scalar dead exit have distinct iterator observations. -/
theorem terminal_controls :
    let m := MatchRelA4Linked.methods
    let g := RustNfaStep.Controls.graph
    let snow := some (RustDebugChar.ofChar '雪')
    traced m g 3 "" = some ⟨⟨.tested false, 0⟩, [none], 0⟩ ∧
    traced m g 3 "雪" = some ⟨⟨.tested true, 1⟩, [snow, none], 3⟩ ∧
    traced m cycle 2 "雪" = some ⟨⟨.emptied, 1⟩, [snow], 3⟩ := by
  decide +kernel

end RegexRel.SourceMatch.Validator
