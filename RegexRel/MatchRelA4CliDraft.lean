module

public import RegexRel.MatchRelA4CliDraftImage

@[expose] public section
namespace RegexRel.MatchRelA4CliDraft

open MatchJSON (Text lit dec quoted Decision)
open MatchCLI (Status Reply Issue CI Process)
open MatchText (Figures metrics)
open MatchRelA4CliTiming (pinnedFinalizer pinnedTimingLine finalizeText)

def layout : List String → List Text → Text
  | [tail], [] => lit tail
  | pre :: tail, field :: fields => lit pre ++ field ++ layout tail fields
  | _, _ => []

def joinDraft : List Text → Text
  | [] => []
  | [line] => line
  | line :: next :: more => line ++ ('\n' :: joinDraft (next :: more))

def verdictIndex : Status → Nat
  | .yes => 0
  | .no => 1
  | .unknown => 2
  | .unsupported => 3

structure DraftReport where
  verdict : Status
  witness : Option Text
  message : Text
  input : Option String
  issue : Option Issue
  figures : Figures
  right : Option Nat

def reportProjection (reply : Reply) : DraftReport :=
  let figures := (metrics reply).1
  match reply with
  | .normal doc =>
    match doc.pre.d with
    | .yes subject => ⟨.yes, some (quoted subject), [], none, none, figures, none⟩
    | .no subject =>
      ⟨.no, none, lit (MatchReport.message .exhausted), some subject, none, figures, none⟩
    | .unknown limit =>
      ⟨.unknown, none, lit (MatchReport.message (if limit then .limit else .timeout)),
        none, none, figures, none⟩
  | .declined issue =>
    ⟨.unsupported, none, lit issue.issue.message, some "regex", some issue.issue, figures, none⟩

def draftStates (image : DraftImage) (r : DraftReport) : Text :=
  let f := r.figures
  let right := match r.right with
    | none => lit "-"
    | some n => dec n
  layout image.states [dec f.counters.left, right, dec f.counters.visited, dec f.cap,
    dec f.counters.generated, dec f.timeout]

def runDraft (image : DraftImage) (stats : Bool) (r : DraftReport) : Text :=
  let first := [lit ((image.labels[verdictIndex r.verdict]?).getD "")]
  let witness := (r.witness.map fun value => layout image.witness [value]).toList
  let diagnostic := if r.verdict == .yes then [] else
    [layout image.reason [r.message]] ++
      (r.input.map fun subject => layout image.input [lit subject]).toList ++
      (r.issue.map fun e =>
        [layout image.location [dec e.loc.start, dec e.loc.stop],
          layout image.hint [lit (MatchCLI.hint e.tip)]]).getD []
  let footer := if stats || (image.forceUnknownStats && r.verdict == .unknown) then
    [draftStates image r, lit pinnedFinalizer.marker] else []
  joinDraft (first ++ witness ++ diagnostic ++ footer ++ [[]])

private theorem layout_nil : lit "" = [] := rfl

theorem pinned_draft_states_exact (r : DraftReport) (absent : r.right = none) :
    draftStates pinnedDraft r = MatchText.states r.figures := by
  simp only [draftStates, absent, pinnedDraft, layout, MatchText.states, List.append_assoc]
  rfl

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
/-- The projection covers configured Match reports, with no right graph
    and no orientation-selection statistics. The successful serde_json
    string quote and the Display/array/join semantics are external calls. -/
theorem pinned_match_draft_exact (stats : Bool) (reply : Reply) :
    runDraft pinnedDraft stats (reportProjection reply) = MatchText.beforeTiming stats reply := by
  cases reply with
  | normal doc =>
    rcases doc with ⟨⟨decision, config, counters, phases⟩, rendering⟩
    cases decision with
    | yes subject | no subject =>
      cases stats <;>
        simp only [runDraft, reportProjection, draftStates, MatchText.states, pinnedDraft,
          MatchText.beforeTiming, MatchText.verbose, MatchText.metrics, MatchText.body,
          MatchText.payload, MatchText.detail, MatchText.lead, MatchText.yesLead, MatchText.noLead,
          MatchText.slot, MatchCLI.status, MatchCLI.statusOf, MatchReport.message, verdictIndex,
          joinDraft, layout, layout_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.map_some, Option.map_none, Option.toList_some, Option.toList_none, Option.getD_some,
          Option.getD_none, List.nil_append, List.cons_append, List.append_nil, List.append_assoc,
          Bool.or_false, Bool.false_or, Bool.true_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          BEq.beq, reduceCtorEq, decide_true, decide_false, pinnedFinalizer] <;> rfl
    | unknown limit =>
      cases limit <;> cases stats <;>
        simp only [runDraft, reportProjection, draftStates, MatchText.states, pinnedDraft,
          MatchText.beforeTiming, MatchText.verbose, MatchText.metrics, MatchText.body,
          MatchText.payload, MatchText.detail, MatchText.lead, MatchText.stopLead, MatchText.reason,
          MatchText.slot, MatchCLI.status, MatchCLI.statusOf, MatchReport.message, verdictIndex,
          joinDraft, layout, layout_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.map_none, Option.toList_none, Option.getD_some, Option.getD_none, List.nil_append,
          List.cons_append, List.append_nil, List.append_assoc, Bool.false_or, Bool.true_or, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, BEq.beq, reduceCtorEq, decide_true, decide_false,
          pinnedFinalizer] <;> rfl
  | declined issue =>
    cases stats <;>
      simp only [runDraft, reportProjection, draftStates, MatchText.states, pinnedDraft,
        MatchText.beforeTiming, MatchText.verbose, MatchText.metrics, MatchText.body,
        MatchText.payload, MatchText.lead, MatchText.rejectLead, MatchText.issueTail, MatchText.slot,
        MatchCLI.status, verdictIndex, joinDraft, layout, layout_nil, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.map_some, Option.map_none, Option.toList_some,
        Option.toList_none, Option.getD_some, List.nil_append, List.cons_append, List.append_nil,
        List.append_assoc, Bool.or_false, Bool.false_or, Bool.true_or, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte, BEq.beq, reduceCtorEq, decide_true, decide_false, pinnedFinalizer] <;> rfl

/-- Formatting and refreshing the pinned Match draft produces the same
    stdout bytes as the established model. The print call consumes those
    bytes, after the modeled refresh and range check have succeeded. -/
theorem pinned_match_text_bytes (stats : Bool) (reply : Reply) (oldTotal : Nat) :
    let phases := (metrics reply).2.1
    let rendering := (metrics reply).2.2
    finalizeText pinnedFinalizer pinnedTimingLine (runDraft pinnedDraft stats (reportProjection reply))
      phases rendering oldTotal =
      if MatchCLI.elapsed (.result reply) < 2^128 then some (MatchText.bytes stats reply) else none := by
  dsimp only
  rw [pinned_match_draft_exact, MatchRelA4CliTiming.pinned_text_output, MatchText.elapsed_metrics]

def textProcess (stats : Bool) (ci : CI) (reply : Reply) (oldTotal : Nat) : Option Process := do
  let phases := (metrics reply).2.1
  let rendering := (metrics reply).2.2
  let output ← finalizeText pinnedFinalizer pinnedTimingLine
    (runDraft pinnedDraft stats (reportProjection reply)) phases rendering oldTotal
  return ⟨MatchCLI.exitCode ci (MatchCLI.status reply), output, ByteArray.empty⟩

theorem pinned_match_text_process (stats : Bool) (ci : CI) (reply : Reply) (oldTotal : Nat) :
    textProcess stats ci reply oldTotal = MatchText.runText stats ci (.result reply) := by
  unfold textProcess MatchText.runText
  dsimp only
  rw [pinned_match_text_bytes]
  split <;> rfl

def fixtureReply (decision : Decision) : Reply :=
  .normal ⟨⟨decision, ⟨false, 1, 1, 1, false⟩, ⟨1, 1, 1⟩, ⟨0, 0, 0, 0, 0⟩⟩, 0⟩

theorem witness_prefix_mutation_distinguished :
    let subject := reportProjection (fixtureReply (.yes "雪"))
    runDraft pinnedDraft false subject = lit "YES\nmatched input: \"雪\"\n" ∧
    runDraft badWitnessDraft false subject = lit "YES\nmatched value: \"雪\"\n" := by
  decide +kernel

theorem unknown_stats_mutation_distinguished :
    let reply := fixtureReply (.unknown false)
    MatchText.locate MatchText.slot (runDraft pinnedDraft false (reportProjection reply)) ≠ none ∧
    MatchText.locate MatchText.slot (runDraft missingUnknownStatsDraft false (reportProjection reply)) = none := by
  refine ⟨?_, by decide +kernel⟩
  rw [pinned_match_draft_exact]
  change MatchText.locate MatchText.slot
    ((MatchText.body (fixtureReply (.unknown false)) ++
      ('\n' :: (MatchText.states (metrics (fixtureReply (.unknown false))).1 ++ ['\n']))) ++
      (MatchText.slot ++ ['\n'])) ≠ none
  rw [MatchText.stats_locate]
  exact Option.some_ne_none _

end RegexRel.MatchRelA4CliDraft
