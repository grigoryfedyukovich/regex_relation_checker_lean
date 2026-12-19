module

public import RegexRel.MatchRelG3LookupArrays
public import RegexRel.MatchRelC3SeenControls
public import RegexRel.MatchRelA4Replay

@[expose] public section
namespace RegexRel.MatchRelG3LookupPilotControls

open MatchRelA1LookupArrays (eval)
open MatchRelA1MirCaptured (captured guardChanged branchChanged)
open MatchRelC3Timed (Invocation pinnedDefault pinnedWorker)
open MatchRelC3Timed.Controls (lateSamples)
open MatchRelC3Seen.Controls (Observation collisions)

def unicodeBoundaryLabels : Array Interval :=
  #[⟨0xD7FE, 0xD7FF⟩, ⟨0xE000, 0xE001⟩, ⟨0x10FFFF, 0x10FFFF⟩]

/-- T01 at the concrete lookup leaf includes the end of each Unicode
    scalar range, both sides of ordinary gaps and the last scalar. -/
theorem t01_unicode_array :
    eval captured #[] ⟨0, by decide⟩ = .ok false ∧
    eval captured unicodeBoundaryLabels ⟨0xD7FD, by decide⟩ = .ok false ∧
    eval captured unicodeBoundaryLabels ⟨0xD7FE, by decide⟩ = .ok true ∧
    eval captured unicodeBoundaryLabels ⟨0xD7FF, by decide⟩ = .ok true ∧
    eval captured unicodeBoundaryLabels ⟨0xE000, by decide⟩ = .ok true ∧
    eval captured unicodeBoundaryLabels ⟨0xE001, by decide⟩ = .ok true ∧
    eval captured unicodeBoundaryLabels ⟨0xE002, by decide⟩ = .ok false ∧
    eval captured unicodeBoundaryLabels ⟨0x10FFFE, by decide⟩ = .ok false ∧
    eval captured unicodeBoundaryLabels ⟨0x10FFFF, by decide⟩ = .ok true := by
  repeat' apply And.intro
  all_goals cbv

/-- The two remaining accepted T02 edits reach the original array caller's
    arithmetic trap and short branch. The tested operands are generated. -/
theorem t02_array_guard_and_branch :
    eval captured #[] ⟨97, by decide⟩ = .ok false ∧
    eval guardChanged #[] ⟨97, by decide⟩ = .error .trap ∧
    eval captured #[⟨97, 97⟩] ⟨97, by decide⟩ = .ok true ∧
    eval branchChanged #[⟨97, 97⟩] ⟨97, by decide⟩ = .ok false := by
  repeat' apply And.intro
  all_goals cbv

def replay (subject : String) : Option MatchRelA4Matches.Result :=
  MatchRelA4Matches.execute MatchRelA4Matches.pinnedMatches MatchRelA4ArrayLookup.methods
    MatchRelA4.Controls.cycle 2 (RustPublicParsedMatch.sourceWord subject)

def timed (deadline : Nat) (subject : String) : Option Observation :=
  let inputs : Invocation := ⟨MatchRelA4.Controls.cycle, 2, 2, deadline, subject, lateSamples⟩
  (MatchRelC3Seen.execute collisions pinnedDefault pinnedWorker MatchRelA4ArrayLookup.methods inputs).toOption.map
    fun out => ⟨out.stop, out.state.subset, out.state.seen.map RustResidualCache.Entry.key,
      out.report.visitedStates, out.report.generatedTransitions, out.report.analysisMs, out.elapsedReads⟩

/-- T03 through the current linked calls. The replay rejects at the first
    empty subset. The timed call visits it and then either performs the
    suffix transition or times out before charging that transition. -/
theorem t03_latest_replay_and_timed :
    replay "" = some ⟨true, .acceptance, 0⟩ ∧
    replay "a雪" = some ⟨false, .literal, 1⟩ ∧
    timed 100 "a雪" = some ⟨.decided false, [], [[], [0, 1]], 2, 2, 8, 3⟩ ∧
    timed 4 "a雪" = some ⟨.timeout, [], [[], [0, 1]], 2, 1, 8, 3⟩ := by
  decide +kernel

end RegexRel.MatchRelG3LookupPilotControls
