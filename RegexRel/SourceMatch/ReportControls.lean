module

public import RegexRel.SourceMatch.ReportGetters
public import RegexRel.SourceMatch.TimedControls

/-!
# Whole worker, dispatcher and validation controls

Use the one-state snow-character graph and concrete byte iterator. All
table keys hash to zero. In the altered replay case, only the validator's
subject is replaced. The positive control keeps the original word.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Report.Controls

open MatchRelC3Timed (BackendResult)
open MatchRelC3Timed.Controls (lateSamples)
open RustNfaMatch.Controls (one)
open MatchReport (Record)
open MatchRelG3RawNfa (parameters)
open MatchRelA4ValidateDecode (Error)
open MatchJSON (Measured)

def methods := Edges.methods binary (Edges.packed false)
def timing : Measured := ⟨1,2,3,0⟩

def positive : BackendResult := ⟨.found, some "雪", some "in_language", 1, 1, 4, 0⟩

def before := MatchReport.fromOutcome (parameters {} timing one) "雪" positive.raw

def attempt (s replaySubject : String) (cap deadline : Nat) :
    Option (List Event × Record × Except Error Unit) := do
  let (b, _, _) ← Timed.Controls.check ⟨one, 1, cap, deadline, s, lateSamples⟩
  let y ← draft {cap := cap.toUInt64, deadline := deadline.toUInt64} timing one s b
  traced methods timing one 1 replaySubject y

def observe (s : String) (cap deadline : Nat) :=
  (attempt s s cap deadline).map fun (events, y, result) =>
    (result.isOk, y.id, y.witness, y.input, [y.counters.visited, y.counters.generated,
      y.phases.validate, y.total, events.length])

theorem worker_report_controls :
    observe "雪" 1 1 = some (true, "match.yes", some ⟨"雪", "in_language", 1⟩,
      none, [1, 1, 3, 10, 4]) ∧
    observe "a雪" 2 100 = some (true, "match.no", none, some "a雪", [2, 2, 3, 14, 4]) ∧
    observe "a雪" 1 100 = some (true, "match.state_limit", none, none, [1, 1, 0, 7, 0]) ∧
    observe "雪雪a" 1 4 = some (true, "match.timeout", none, none, [1, 1, 0, 11, 0]) ∧
    observe "" 0 0 = some (true, "match.yes", some ⟨"", "in_language", 0⟩,
      none, [1, 0, 3, 6, 4]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem subject_mutation :
    (attempt "雪" "a" 1 1).map (fun (events, y, result) =>
        (events.length, y.phases.validate, y.total, y.witness, result.isOk)) =
      some (3, 0, 7, some ⟨"雪", "in_language", 1⟩, false) := by
  decide +kernel

set_option maxRecDepth 5000 in
theorem changed_replay_error :
    validate methods timing one 1 "a" before =
      some (before, .error (.internal
        "match(\"a\") reported true but independent NFA replay says false")) := by
  have check := reject_mismatch methods timing one 1 "a" before true false
    rfl (by decide +kernel) (by decide)
  have message : mismatchError "a" true false = .internal
      "match(\"a\") reported true but independent NFA replay says false" := by decide +kernel
  rw [check, message]

theorem forged_negative :
    let forged := { before with verdict := MatchCLI.Status.no }
    validate methods timing one 1 "雪" forged =
      some (forged, .error (mismatchError "雪" false true)) := by
  exact reject_mismatch _ _ _ _ _ _ _ _ rfl (by decide +kernel) (by decide)

/-- Replaying the correct subject cannot detect this kind of corruption.
The proof of the witness value must come from the worker and constructor. -/
theorem wrong_witness :
    let wrong := { before with witness := some ⟨"a", "wrong_relation", 17⟩ }
    let repaired := MatchReport.commitCheck wrong timing.validationMs
    validate methods timing one 1 "雪" wrong = some (repaired, .ok ()) ∧
      repaired.witness = some ⟨"a", "in_language", 17⟩ := by
  dsimp only
  refine ⟨?_, rfl⟩
  rw [matched_replay _ _ _ _ _ _ true rfl (by decide +kernel)]
  exact ite_eq_left (by decide +kernel)

theorem timing_overflow :
    draft {} {timing with parsingMs := 2^128 - 6} one "雪" positive = none ∧
    validate methods {timing with validationMs := 2^128 - 7} one 1 "雪" before = none ∧
    validate methods {timing with validationMs := 2^128} one 1 "雪" before = none := by
  refine ⟨?_, ?_, ?_⟩
  · rw [draft_checked]
    exact ite_eq_right (by decide +kernel)
  all_goals
    rw [matched_replay _ _ _ _ _ _ true rfl (by decide +kernel)]
    exact ite_eq_right (by decide +kernel)

end RegexRel.SourceMatch.Report.Controls
