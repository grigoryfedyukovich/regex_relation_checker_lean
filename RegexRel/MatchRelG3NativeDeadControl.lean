module

public import RegexRel.MatchRelG3LookupPilotControls

@[expose] public section
namespace RegexRel.MatchRelG3NativeDeadControl

open RustNfaArena (Nfa)
open RustNfaMatch (Key)
open MatchRelA4Matches (Block Result execute pinnedMatches ignoredEmptyBranch)
open RustPublicParsedMatch (sourceWord)

def labeled : Nfa :=
  let snow : RustAstAdapter.CheckedSet :=
    ⟨[⟨0x96EA, 0x96EA⟩], by simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩
  ⟨[⟨[], [⟨snow, 1⟩]⟩, ⟨[], []⟩], 0, 1⟩

def run (plan : List Block) (graph : Nfa) (subject : String) : Option Result :=
  execute plan MatchRelA4ArrayLookup.methods graph 2 (sourceWord subject)

/-- The captured control-flow variant and the test-only Rust source edit
    are compared by the driver on the same original-orientation inputs. -/
theorem early_dead_observation :
    run pinnedMatches MatchRelA4.Controls.cycle "a雪" = some ⟨false, .literal, 1⟩ ∧
    run ignoredEmptyBranch MatchRelA4.Controls.cycle "a雪" = some ⟨false, .acceptance, 2⟩ ∧
    run pinnedMatches labeled "雪aδ" = some ⟨false, .literal, 2⟩ ∧
    run ignoredEmptyBranch labeled "雪aδ" = some ⟨false, .acceptance, 3⟩ := by
  decide +kernel

end RegexRel.MatchRelG3NativeDeadControl
