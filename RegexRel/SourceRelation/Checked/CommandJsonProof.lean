module

public import RegexRel.SourceRelation.Checked.CommandRender

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open MatchJSON (Text lit quoted dec cat fixed gap marker total sum)
open MatchCLI (utf)
open SourceMatch

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open MatchRelA4PrettyJson (JsonValue pretty pack separate indent)

def reportJSON (r : RenderReport) (elapsed full : Nat) : JsonValue :=
  let f := r.fields
  let backend := pack MatchRelA4CliJson.backendFields
    [some (.string f.backend.name), some (.string f.backend.version),
      some (.string f.backend.orientation), none]
  let error := r.error.map fun e =>
    pack MatchRelA4CliJson.frontendFields
      [some (.string e.kind.label), some (.string e.message), some (.number e.location.start),
        some (.number e.location.stop), e.hint.map JsonValue.string]
  let diagnostic := pack MatchRelA4CliJson.diagnosticFields
    [some (.string f.diagnostic.1), some (.string f.diagnostic.2),
      r.input.map JsonValue.string, error, some (.array (f.assumptions.map JsonValue.string))]
  let statistics := pack MatchRelA4CliJson.statisticsFields
    [some (.number f.counts.1), f.counts.2.1.map JsonValue.number,
      some (.number f.counts.2.2.1), some (.number f.counts.2.2.2),
      some (.number f.limits.1), some (.number f.limits.2.1),
      some (.string (RenderDerive.alphabetName f.limits.2.2)),
      some (MatchRelA4PrettyJson.timing r.phases elapsed full)]
  let semantics := pack MatchRelA4CliJson.semanticsFields
    [some (.string f.semantics.1), some (.string f.backend.witnessOrder),
      some (.string f.semantics.2.1), some (.flag f.semantics.2.2.1), some (.flag f.semantics.2.2.2)]
  pack MatchRelA4CliJson.reportFields
    [some (.string f.schema), some (.string f.tool), some backend, some (.string f.query),
      some (.string (RenderDerive.verdictName f.verdict)), f.witness.map RenderDerive.encodeWitness,
      some diagnostic, some statistics, some semantics]

private theorem array_rows (xs : List String) (nonempty : xs ≠ []) :
    (jsonArrayRows xs).text =
      lit "      " ++ separate (',' :: indent 3) (xs.map quoted) ++ ['\n'] := by
  match xs with
  | [] => exact False.elim (nonempty rfl)
  | [s] => rfl
  | s :: next :: rest =>
    have ih := array_rows (next :: rest) (by simp)
    simp only [jsonArrayRows, Rendering.join, cat, fixed, MatchJSON.stringField, List.map_cons,
      separate, List.append_assoc, ih]
    rfl

private theorem assumption_rows (xs : List String) :
    (jsonAssumptions xs).text = lit "    \"assumptions\": " ++
      pretty 6 2 (.array (xs.map JsonValue.string)) ++ ['\n'] := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    have mapped : List.map (pretty 5 3) (List.map JsonValue.string rest) = rest.map quoted := by
      rw [List.map_map]
      rfl
    have rows := array_rows (x :: rest) (by simp)
    simp only [jsonAssumptions, Rendering.join, cat, fixed, rows,
      List.map_cons, pretty, mapped, List.append_assoc]
    change lit "    \"assumptions\": [\n" ++
      (lit "      " ++ (separate (',' :: indent 3) (quoted x :: rest.map quoted) ++ lit "\n    ]\n")) = _
    have front : lit "    \"assumptions\": [\n" ++ lit "      " =
        (lit "    \"assumptions\": " ++ ['[']) ++ indent 3 := rfl
    have ending : lit "\n    ]\n" = indent 2 ++ [']'] ++ ['\n'] := rfl
    simp only [← List.append_assoc]
    rw [front, ending]
    simp only [List.append_assoc]

set_option maxHeartbeats 2500000 in
set_option linter.unusedSimpArgs false in
/-- The shared Serde schema yields the same draft as the proved split,
including nullable frontend hints and omitted diagnostic fields. -/
theorem json_draft_schema (r : RenderReport) (elapsed full : Nat) :
    pretty 8 0 (reportJSON r elapsed full) = jsonDraft r elapsed full := by
  have assumptions := assumption_rows r.fields.assumptions
  have alphabet (b : Bool) (tail : Text) :
      lit "\n    \"alphabet\": \"" ++
        ((if b then lit "ascii\",\n" else lit "unicode\",\n") ++ tail) =
      lit "\n    \"alphabet\": " ++
        (quoted (if b then "ascii" else "unicode") ++ (',' :: '\n' :: tail)) := by
    cases b <;> rfl
  have flags (b : Bool) : (if b then lit "true" else lit "false") = lit (toString b) := by
    cases b <;> rfl
  cases hw : r.fields.witness <;> cases hi : r.input <;>
    cases hc : r.fields.counts.2.1 <;> cases he : r.error
  all_goals
    simp only [reportJSON, jsonDraft, jsonHead, jsonTail, MatchJSON.assembled,
      pack, MatchRelA4CliJson.reportFields, MatchRelA4CliJson.backendFields,
      MatchRelA4CliJson.diagnosticFields, MatchRelA4CliJson.statisticsFields,
      MatchRelA4CliJson.semanticsFields, MatchRelA4CliJson.frontendFields,
      RenderDerive.encodeWitness, MatchRelA4CliJson.witnessFields, RenderDerive.alphabetName,
      MatchRelA4PrettyJson.timing, MatchRelA4CliJson.timingFields,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.filterMap_cons, List.filterMap_nil,
      Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.toList_some,
      Option.toList_none, hw, hi, hc, he, Rendering.join, cat, fixed, jsonStringLine, jsonOptional,
      jsonWitness, jsonDiagnosticError, MatchJSON.stringField, MatchJSON.number, Rendering.secondCount,
      MatchJSON.visits, MatchJSON.moves, MatchJSON.copied, MatchJSON.maxStates, MatchJSON.timeoutMs,
      MatchJSON.alphabet, MatchJSON.mode, MatchJSON.times, MatchJSON.parsing, MatchJSON.building,
      MatchJSON.backTime, MatchJSON.extraction, MatchJSON.validation, MatchJSON.wrap, MatchJSON.pair,
      MatchJSON.commaNat, MatchJSON.numeric, MatchJSON.via, MatchJSON.select, MatchJSON.flag,
      MatchJSON.marker, MatchJSON.rendering, MatchJSON.total, MatchJSON.gap,
      pretty, separate, List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte,
      List.append_nil, List.nil_append, List.cons_append, List.append_assoc, assumptions]
  all_goals
    simp only [alphabet, flags]
    try rfl
  all_goals
    rename_i error
    cases h : error.hint <;>
      simp only [h, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        jsonStringLine, fixed, pretty, separate, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append] <;> rfl

/-- The two successive byte edits retain the same prefix, gap and tail. -/
theorem json_number_edits (r : RenderReport) (old prior elapsed full : Nat) :
    JsonOut.edit "rendering_ms" old elapsed (utf (jsonDraft r old prior)) =
      some (.ok (utf (jsonDraft r elapsed prior))) ∧
    JsonOut.edit "total_ms" prior full (utf (jsonDraft r elapsed prior)) =
      some (.ok (utf (jsonDraft r elapsed full))) := by
  constructor
  · exact JsonOut.edit_split _ _ _ (jsonHead r).text
      (gap ++ ((marker total ++ dec prior) ++ jsonTail r)) (jsonHead r).safe.1
  · simp only [jsonDraft, MatchJSON.separate_total]
    exact JsonOut.edit_split "total_ms" _ _ _ _ (MatchJSON.safe_to_total (jsonHead r) elapsed)

theorem json_edits_ready {mir cli : String} (image : RenderContinuation.Image mir cli)
    (header : ByteArray) (r : RenderReport) (old prior elapsed : Nat) :
    RenderContinuation.execute image.code image.returnCode.code header 99
      (.ok (utf (jsonDraft r old prior))) ⟨old, elapsed, prior, sum r.phases elapsed⟩ =
      some (.ready (utf (jsonOutput r elapsed)) 99) := by
  obtain ⟨first, second⟩ := json_number_edits r old prior elapsed (sum r.phases elapsed)
  have ready := RenderContinuation.json_ready image header
    ⟨old, elapsed, prior, sum r.phases elapsed⟩
    (utf (jsonDraft r old prior)) (utf (jsonDraft r elapsed prior))
    (utf (jsonDraft r elapsed (sum r.phases elapsed))) first second
  have append := JsonOut.utf_append (jsonDraft r elapsed (sum r.phases elapsed)) ['\n']
  exact ready.trans (congrArg (fun bytes => some (RenderContinuation.Effect.ready bytes 99)) append.symm)

/-- The live timing refresh supplies exactly the operands of the two edits.
The base serializer uses the first five timing fields of the returned report. -/
theorem json_measured_ready {mir cli : String} (image : RenderContinuation.Image mir cli)
    (header : ByteArray) (r : RenderReport) (span : Clock.Span) (prior : Nat)
    (typed : r.fields.baseTimings = MatchRelA4ReportLeaves.timingFields r.phases 0 prior)
    (fits : MatchJSON.Fits128 r.phases span.millis) :
    TimedJsonDraft.refreshReport r.fields span.millis =
      some {r.fields with baseTimings :=
        MatchRelA4ReportLeaves.timingFields r.phases span.millis (sum r.phases span.millis)} ∧
    RenderContinuation.execute image.code image.returnCode.code header 99
      (.ok (utf (jsonDraft r 0 prior))) ⟨0, span.millis, prior, sum r.phases span.millis⟩ =
      some (.ready (utf (jsonOutput r span.millis)) 99) :=
  ⟨TimedJsonDraft.refresh_report r.fields r.phases span.millis prior typed fits,
    json_edits_ready image header r 0 prior span.millis⟩

/-- The timed serializer and its checked post-render control flow emit the
same bytes as the command renderer for every supported report shape. -/
theorem render_json_exact {mir cli : String} (image : RenderContinuation.Image mir cli)
    (header : ByteArray) (stats : Bool) (r : RenderReport) (span : Clock.Span) (prior : Nat)
    (typed : r.fields.baseTimings = MatchRelA4ReportLeaves.timingFields r.phases 0 prior)
    (fits : MatchJSON.Fits128 r.phases span.millis) :
    ((AnalysisRender.timings r.fields span.millis).bind fun times =>
      RenderContinuation.execute image.code image.returnCode.code header 99
        (.ok (utf (pretty 8 0 (reportJSON r times.old times.oldTotal)))) times) =
      some (.ready (render true stats r span) 99) := by
  have measured := AnalysisRender.timings_exact r.fields r.phases span.millis prior typed fits
  rw [measured, Option.bind_some]
  change RenderContinuation.execute image.code image.returnCode.code header 99
    (.ok (utf (pretty 8 0 (reportJSON r 0 prior)))) ⟨0, span.millis, prior, sum r.phases span.millis⟩ =
      some (.ready (utf (jsonOutput r span.millis)) 99)
  rw [json_draft_schema]
  exact json_edits_ready image header r 0 prior span.millis

end RegexRel.SourceRelation.Checked.Command42
