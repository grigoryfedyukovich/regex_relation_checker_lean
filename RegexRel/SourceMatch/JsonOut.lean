module

public import RegexRel.SourceMatch.JsonOutWriter

/-!
Pretty JSON continuation of run bb88–108. The initial report contains
the previous rendering duration. The separate observed elapsed value is
used only after success of to_string_pretty. All returns before _print
skip the line feed as well as publication. Sink behavior and CI policy
belong to the caller.
-/
@[expose] public section
namespace RegexRel.SourceMatch.JsonOut
open MatchCLI (Reply utf elapsed)
open MatchJSON (Text lit sum)
open MatchRelA4CliJson (pinnedJson SerdeInvocation)
open MatchRelG3CliControl (RunError)
open MatchRelF3 (jsonBytes jsonDraft)

def next (result : Result) (k : ByteArray → Result) : Result :=
  match result with
  | none => none
  | some (.error e) => some (.error e)
  | some (.ok x) => k x

def emit (x : ByteArray) : Result := some (.ok (x ++ utf ['\n']))

def patches (old new oldTotal newTotal : Nat) (x : ByteArray) : Result :=
  next (edit pinnedJson.renderingKey old new x) fun y =>
    next (edit pinnedJson.totalKey oldTotal newTotal y) emit

def finish (call : SerdeInvocation) (draft : ByteArray) : Result :=
  let phases := (MatchText.metrics call.reply).2.1
  let now := (MatchText.metrics call.reply).2.2
  match MatchRelA4ReportLeaves.refreshTotal phases now call.previousTotal with
  | none => none
  | some total => patches call.previousRendering now call.previousTotal total draft

def serdeError (message : String) : RunError :=
  ⟨3,lit ("internal error while rendering JSON: " ++ message)⟩

def run (write : Write) (call : SerdeInvocation) : Result :=
  match serialize write call with
  | .error message => some (.error (serdeError message))
  | .ok draft => finish call draft

def render (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply) (old : Nat) :
    Option (Except RunError ByteArray) :=
  run collect (invocation b m r old)

theorem first_absent (old new total total' : Nat) (draft : ByteArray)
    (absent : find draft (formatArg "rendering_ms" old) = none) :
    patches old new total total' draft =
      some (.error ⟨3,lit "internal error while finalizing JSON timing field \"rendering_ms\""⟩) := by
  simp only [patches,pinnedJson]
  rw [ (edit_missing ..).mpr ((find_miss ..).mp absent)]
  rfl

theorem second_absent (old new total total' : Nat) (draft changed : ByteArray)
    (first : edit "rendering_ms" old new draft = some (.ok changed))
    (absent : find changed (formatArg "total_ms" total) = none) :
    patches old new total total' draft =
      some (.error ⟨3,lit "internal error while finalizing JSON timing field \"total_ms\""⟩) := by
  simp only [patches,pinnedJson,first,next]
  rw [(edit_missing ..).mpr ((find_miss ..).mp absent)]
  rfl

theorem patches_exact (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply) (old new : Nat) :
    patches old new (sum (MatchText.metrics r).2.1 old) (sum (MatchText.metrics r).2.1 new)
      (utf (jsonDraft b m r old)) = some (.ok (utf (jsonDraft b m r new ++ ['\n']))) := by
  simp only [patches,edit_rendering,next,edit_total,emit,utf_append]

theorem refresh_reject (call : SerdeInvocation) (draft : ByteArray)
    (over : 2^128 ≤ elapsed (.result call.reply)) : finish call draft = none := by
  simp only [finish, MatchRelA4ReportLeaves.refresh_total_exact, MatchText.elapsed_metrics,
    ite_eq_right (Nat.not_lt_of_ge over)]

theorem finish_exact (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply) (old : Nat) :
    finish (invocation b m r old) (utf (jsonDraft b m r old)) =
      if elapsed (.result r) < 2^128 then some (.ok (jsonBytes b m r)) else none := by
  simp only [finish, invocation, MatchRelA4CliJson.capturedSerde,
    MatchRelA4ReportLeaves.refresh_total_exact, ← MatchText.elapsed_metrics]
  by_cases t : sum (MatchText.metrics r).2.1 (MatchText.metrics r).2.2 < 2^128 <;>
    simp only [t, ↓reduceIte]
  · exact patches_exact b m r old _

theorem serialization_error (write : Write) (call : SerdeInvocation) (msg : String)
    (failed : serialize write call = .error msg) :
    run write call = some (.error ⟨3,lit ("internal error while rendering JSON: " ++ msg)⟩) := by
  rw [run, failed]
  rfl

theorem first_error (write : Write) (call : SerdeInvocation) (done later : List Text)
    (part : Text) (mid : ByteArray) (msg : String)
    (steps : chunks call = some (done ++ part :: later))
    (before : MatchRelA4PrettyFormatter.writeChunks write ByteArray.empty done = .ok mid)
    (failed : write mid part = .error msg) :
    run write call = some (.error (serdeError msg)) := by
  apply serialization_error
  rw [serialize, steps]
  exact write_fail _ _ _ _ _ _ _ before failed

theorem run_exact (write : Write) (b : RegexConfig.Backend) (m : MatchOrient.Mode)
    (r : Reply) (old : Nat) (ok : WriterOk write (invocation b m r old)) :
    run write (invocation b m r old) =
      if elapsed (.result r) < 2^128 then some (.ok (jsonBytes b m r)) else none := by
  rw [run, serialize_exact _ _ _ _ _ ok]
  exact finish_exact b m r old

theorem render_exact (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply) (old : Nat) :
    render b m r old =
      if elapsed (.result r) < 2^128 then some (.ok (jsonBytes b m r)) else none :=
  run_exact _ _ _ _ _ (collect_ok _)

theorem render_cli (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply) (old : Nat) :
    render b m r old =
      MatchRelG3CliControl.jsonOutput MatchRelA4Numeric.capturedNumericPretty b m r old := by
  rw [render_exact, MatchRelG3CliControl.jsonOutput,
    MatchRelA4Numeric.captured_numeric_json_publication]
  split <;> rfl

theorem render_pretty (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply) (old : Nat) :
    render b m r old = MatchRelG3CliControl.jsonOutput MatchRelA4PrettyJson.prettyCall b m r old := by
  rw [render_exact, MatchRelG3CliControl.jsonOutput, MatchRelA4PrettyJson.pretty_json_process_exact]
  split <;> rfl

theorem render_success_iff (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply)
    (old : Nat) (x : ByteArray) :
    render b m r old = some (.ok x) ↔
      elapsed (.result r) < 2^128 ∧ x = jsonBytes b m r := by
  rw [render_exact]
  split <;> simp_all [eq_comm]

theorem render_error_impossible (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply)
    (old : Nat) (err : RunError) : render b m r old ≠ some (.error err) := by
  rw [render_exact]
  split <;> simp

theorem render_stale (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply) (old other : Nat) :
    render b m r old = render b m r other := by
  rw [render_exact, render_exact]

theorem render_size (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply)
    (old : Nat) (x : ByteArray) (output : render b m r old = some (.ok x)) :
    x.size = (utf (jsonDraft b m r (MatchText.metrics r).2.2)).size + 1 := by
  rw [((render_success_iff ..).mp output).2, jsonBytes, utf_append, ByteArray.size_append]
  rfl

end RegexRel.SourceMatch.JsonOut
