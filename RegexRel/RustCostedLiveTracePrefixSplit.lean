module

public import RegexRel.RustCostedTimedMatchLivePrefix

@[expose] public section

namespace RegexRel.RustCostedLiveTracePrefixSplit

open RustNfaArena (Nfa NfaWF)
open RustNfaMatch (Position Trace Report initial advance)
open RustCostedTimedMatchLivePrefix
open RustCostedTimedMatchStorage (positionCells matchReportCellBudget)
open RustSearchExpand (ObservationSupply)

theorem live_prefix_append {graph slots cap deadline clock start middle final left right}
    (first : LivePrefix graph slots cap deadline clock start left middle)
    (second : LivePrefix graph slots cap deadline clock middle right final) :
    LivePrefix graph slots cap deadline clock start (left ++ right) final := by
  induction second with
  | empty => simpa only [List.append_nil] using first
  | step prior timely moved admitted ih =>
    rw [← List.append_assoc]
    exact .step ih timely moved admitted

/-- Each consumed prefix of the exact run reaches one live position with
    the original continuation. A refused transition leaves the cursor
    at the position before that scalar. -/
theorem trace_has_live_position_after_consumed_prefix {graph slots cap deadline clock position report}
    (consumed remaining : List Scalar)
    (ran : Trace graph slots cap deadline clock (consumed ++ remaining) position report)
    (within : position.cursor + consumed.length ≤ report.position.cursor) :
    ∃ reached, LivePrefix graph slots cap deadline clock position consumed reached ∧
      Trace graph slots cap deadline clock remaining reached report := by
  induction consumed generalizing position with
  | nil => exact ⟨position,.empty,ran⟩
  | cons scalar earlier ih =>
    have joined : Trace graph slots cap deadline clock (scalar::(earlier++remaining)) position report := ran
    cases joined with
    | timeout late =>
      simp only [RustNfaMatch.expired,List.length_cons] at within
      omega
    | limit timely moved fresh full =>
      simp only [RustNfaMatch.atLimit,List.length_cons] at within
      omega
    | @take position scalar more next report timely moved room rest =>
      have advanced : (advance position next).cursor + earlier.length ≤ report.position.cursor := by
        simp only [advance,List.length_cons] at within ⊢
        omega
      obtain ⟨reached,live,continuation⟩ := ih rest advanced
      have first : LivePrefix graph slots cap deadline clock position [scalar] (advance position next) :=
        .step .empty timely moved room
      exact ⟨reached,live_prefix_append first live,continuation⟩

theorem live_trace_position_pending_cells_bounded {resources graph slots cap deadline clock start report}
    (wf : NfaWF resources graph) (fit : graph.states.length ≤ slots)
    (started : RustNfaStep.startSubset graph slots = some start)
    (consumed remaining : List Scalar)
    (ran : Trace graph slots cap deadline clock (consumed ++ remaining) (initial start) report)
    (within : consumed.length ≤ report.position.cursor) :
    ∃ reached, Trace graph slots cap deadline clock remaining reached report ∧
      ∀ scalar key, RustNfaStep.step graph slots reached.subset scalar = some key →
        positionCells reached + key.length ≤ matchReportCellBudget graph.states.length cap := by
  obtain ⟨reached,live,continuation⟩ :=
    trace_has_live_position_after_consumed_prefix consumed remaining ran (by simpa [initial] using within)
  exact ⟨reached,continuation,fun _ _ stepped => live_prefix_with_pending_key_bounded wf fit started live stepped⟩

end RegexRel.RustCostedLiveTracePrefixSplit
