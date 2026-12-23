module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceRelation.Checked.AnalysisRender
public import RegexRel.SourceMatch.JsonOutBinding

/-! The forward relation report's first-party serialization route. The
bound derive bodies supply their field order, borrowed slots, omission
guards, and enum tags. The same generic formatter is used for every
command, on the report that reached the CLI borrow. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.RenderDerive

open SourceMatch
open PublicPin (Body Bound pin33070)
open SourceMatch.Fix04 (runner)
open ProcessPin (pin5478 pin64115 pin64308 pin64676 pin65335 pin66000 pin66629 pin68483 pin69034)
open MatchRelA4PrettyJson (JsonValue pack pretty)
open MatchRelA4CliJson (Schema Field reportFields backendFields witnessFields diagnosticFields
  statisticsFields timingFields semanticsFields)
open MatchJSON (Text)
open JsonOut.SchemaPin (term)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def bodies : List Body :=
  [pin5478,pin33070,pin64115,pin64308,pin64676,pin65335,pin66000,pin66629,pin68483,pin69034]

structure Image (mir cli : String) : Type where
  lib : ∀ body ∈ bodies, Bound body (Artifact.rows mir)
  cliMain : Bound runner (Artifact.rows cli)

def decode (mir cli : String) : Option (Image mir cli) :=
  let library := Artifact.rows mir
  let command := Artifact.rows cli
  if h : bodies.all (·.check library) ∧ runner.check command then
    some ⟨fun b hb => PublicPin.Body.check_iff.mp (List.all_eq_true.mp h.1 b hb),
      PublicPin.Body.check_iff.mp h.2⟩
  else none

theorem serializer_borrow {mir cli : String} (im : Image mir cli) :
    runner.codeAt (Artifact.rows cli) = runner.program ∧
    JsonOut.statement runner 89 0 = some "_142 = &_99;" ∧
    term runner 89 =
      some "_141 = serde_json::to_string_pretty::<regexrel::Report>(copy _142) -> [return: bb90, unwind unreachable];" :=
  ⟨im.cliMain.code,rfl,rfl⟩

theorem report_callbacks {mir cli : String} (im : Image mir cli) :
    (Bound pin69034 (Artifact.rows mir) ∧
      JsonOut.SchemaPin.Valid pin69034 reportFields 13 JsonOut.SchemaPin.reportSites) ∧
    (Bound pin66000 (Artifact.rows mir) ∧
      JsonOut.SchemaPin.Valid pin66000 statisticsFields 12 JsonOut.SchemaPin.statisticsSites) := by
  exact ⟨⟨im.lib pin69034 (by simp [bodies]),JsonOut.SchemaPin.report_operands⟩,
    ⟨im.lib pin66000 (by simp [bodies]),JsonOut.SchemaPin.statistics_operands⟩⟩

def queryCall (x : RelationModel.Request) : Nat × Nat × String :=
  match x with
  | .empty _ => (0,6,"empty")
  | .pair .overlap .. => (1,5,"overlap")
  | .pair .inclusion .. => (2,4,"includes")
  | .pair .equivalence .. => (3,3,"equivalent")

def queryName : String → Option String
  | "empty" => some (queryCall (.empty "")).2.2
  | "overlap" => some (queryCall (.pair .overlap "" "")).2.2
  | "includes" => some (queryCall (.pair .inclusion "" "")).2.2
  | "equivalent" => some (queryCall (.pair .equivalence "" "")).2.2
  | _ => none

def verdictName : MatchCLI.Status → String
  | .yes => "YES"
  | .no => "NO"
  | .unknown => "UNKNOWN"
  | .unsupported => "UNSUPPORTED"

def alphabetName (ascii : Bool) : String := if ascii then "ascii" else "unicode"

theorem variant_operands (x : RelationModel.Request) (v : MatchCLI.Status) (ascii : Bool) :
    term pin5478 (queryCall x).2.1 = some (JsonOut.variant "Query" (queryCall x).1 (queryCall x).2.2 7) ∧
    term pin64115 (5 - JsonOut.ordinal v) = some (JsonOut.variant "Verdict" (JsonOut.ordinal v) (verdictName v) 6) ∧
    term pin33070 (if ascii then 3 else 2) =
      some (JsonOut.variant "Alphabet" (if ascii then 0 else 1) (alphabetName ascii) 4) := by
  refine ⟨?_,?_,?_⟩
  · cases x with
    | empty => rfl
    | pair k => cases k <;> rfl
  · cases v <;> rfl
  · cases ascii <;> rfl

theorem query_exact (x : RelationModel.Request) :
    queryName (Rendering.name x) = some (Rendering.name x) := by
  cases x with
  | empty => rfl
  | pair k => cases k <;> rfl

def encodeWitness (w : MatchReport.Evidence) : JsonValue :=
  pack witnessFields [some (.string w.value),some (.string w.relation),some (.number w.codepoints)]

def encodeTimes (times : List Nat) : JsonValue :=
  pack timingFields (times.map (some ∘ JsonValue.number))

/-- Strictly the forward relation report profile: report metadata and
all numeric fields come from the borrowed report. Missing frontend
diagnostics and orientation selection follow their omission guards.
The unary/binary distinction is the actual optional right-state count. -/
def report (f : AuxRoute.ReportFields) : Option JsonValue := do
  let query ← queryName f.query
  let backend := pack backendFields
    [some (.string f.backend.name),some (.string f.backend.version),some (.string f.backend.orientation),none]
  let diagnostic := pack diagnosticFields
    [some (.string f.diagnostic.1),some (.string f.diagnostic.2),none,none,
      some (.array (f.assumptions.map JsonValue.string))]
  let statistics := pack statisticsFields
    [some (.number f.counts.1),f.counts.2.1.map JsonValue.number,some (.number f.counts.2.2.1),
      some (.number f.counts.2.2.2),some (.number f.limits.1),some (.number f.limits.2.1),
      some (.string (alphabetName f.limits.2.2)),some (encodeTimes f.baseTimings)]
  let semantics := pack semanticsFields
    [some (.string f.semantics.1),some (.string f.backend.witnessOrder),some (.string f.semantics.2.1),
      some (.flag f.semantics.2.2.1),some (.flag f.semantics.2.2.2)]
  return pack reportFields
    [some (.string f.schema),some (.string f.tool),some backend,some (.string query),
      some (.string (verdictName f.verdict)),f.witness.map encodeWitness,some diagnostic,some statistics,some semantics]

def draft {mir cli : String} (_ : Image mir cli) (f : AuxRoute.ReportFields) : Option String :=
  (report f).map (String.ofList ∘ pretty 8 0)

private theorem assumptionLeaves (cfg : MatchJSON.Settings) :
    ((MatchRelA4BaseReport.assumptionStrings cfg).map JsonValue.string).map (pretty 5 3) =
      (MatchRelA4BaseReport.assumptionTexts cfg).map (fun text => '"' :: (text ++ ['"'])) := by
  simp only [MatchRelA4BaseReport.assumptionStrings,List.map_map]
  apply List.map_congr_left
  intro chars mem
  exact (MatchRelA4PrettyJson.pretty_assumption_uses_string cfg chars 3 4 mem).symm

private theorem prettyAssumptions (cfg : MatchJSON.Settings) :
    pretty 6 2 (.array ((MatchRelA4BaseReport.assumptionStrings cfg).map JsonValue.string)) =
      ['['] ++ MatchRelA4PrettyJson.indent 3 ++
        MatchRelA4PrettyJson.separate (',' :: MatchRelA4PrettyJson.indent 3)
          ((MatchRelA4BaseReport.assumptionTexts cfg).map (fun text => '"' :: (text ++ ['"']))) ++
        MatchRelA4PrettyJson.indent 2 ++ [']'] := by
  change ['['] ++ MatchRelA4PrettyJson.indent 3 ++
      MatchRelA4PrettyJson.separate (',' :: MatchRelA4PrettyJson.indent 3)
        (((MatchRelA4BaseReport.assumptionStrings cfg).map JsonValue.string).map (pretty 5 3)) ++
      MatchRelA4PrettyJson.indent 2 ++ [']'] = _
  rw [assumptionLeaves]

set_option linter.unusedSimpArgs false in
theorem draft_exact {mir cli : String} (im : Image mir cli)
    (x : RelationModel.Request) (cfg : MatchJSON.Settings)
    (built : RegexAbsenceCertificate.Prepared) (reply : RustNfaBackend.BackendReport)
    (phases : MatchJSON.Phases)
    (verdict : OutcomeReport.verdict x reply = Publication.status reply.verdict) :
    draft im (ReportReturn.measuredFields x cfg built reply phases) =
      some (AnalysisRender.serializerDraft x cfg built reply phases) := by
  have name := query_exact x
  have plain : verdictName (Publication.status reply.verdict) = Rendering.verdict reply.verdict := by
    cases h : reply.verdict with
    | none => rfl
    | some v => cases v <;> rfl
  simp only [draft,report,ReportReturn.measuredFields,OutcomeReport.model,AuxRoute.model,name,
    Bind.bind,Option.bind_some,verdict,plain,alphabetName,pure,Option.map_some,Function.comp_apply]
  apply congrArg (fun text => some (String.ofList text))
  rcases cfg with ⟨ascii,cap,timeout,repeats,dots⟩
  cases ascii <;> cases dots <;> cases w : reply.witness <;> cases right : (Rendering.sizes built).2
  all_goals
    simp only [pack,reportFields,backendFields,witnessFields,diagnosticFields,statisticsFields,
      timingFields,semanticsFields,Function.comp_apply,List.getElem?_cons_zero,List.getElem?_cons_succ,List.filterMap_cons,
      List.filterMap_nil,List.map_cons,List.map_nil,Option.getD_some,Option.map_none,Option.map_some,
      w,right,encodeWitness,MatchRelA4ReportLeaves.witnessNew,encodeTimes,
      MatchRelA4ReportLeaves.timingFields,AuxRoute.expectedBackend,
      prettyAssumptions,pretty,MatchRelA4PrettyJson.separate,MatchRelA4PrettyJson.indent,MatchJSON.quoted,
      MatchRelA4BaseReport.assumptionTexts,Nat.zero_add,Nat.reduceAdd,Bool.false_eq_true,↓reduceIte,List.nil_append,List.append_nil,List.append_assoc,List.cons_append]
  all_goals
    simp only [AnalysisRender.serializerDraft,AnalysisRender.draftTail,Rendering.prefixJSON,Rendering.lead,
      Rendering.witnessFields,Rendering.secondCount,Rendering.join,AuxRoute.relationText,w,right,
      MatchJSON.cat,MatchJSON.fixed,MatchJSON.stringField,MatchJSON.assumptions,MatchJSON.alphaForm,
      MatchJSON.stateCap,MatchJSON.deadline,MatchJSON.repeats,MatchJSON.dot,MatchJSON.leftCount,
      MatchJSON.visits,MatchJSON.moves,MatchJSON.copied,MatchJSON.maxStates,MatchJSON.timeoutMs,
      MatchJSON.alphabet,MatchJSON.mode,MatchJSON.limits,MatchJSON.times,MatchJSON.parsing,MatchJSON.building,
      MatchJSON.backTime,MatchJSON.extraction,MatchJSON.validation,MatchJSON.assembled,MatchJSON.marker,
      MatchJSON.rendering,MatchJSON.total,MatchJSON.gap,MatchJSON.semantics,MatchJSON.flag,MatchJSON.quantity,
      MatchJSON.commaNat,MatchJSON.numeric,MatchJSON.via,MatchJSON.pair,MatchJSON.wrap,MatchJSON.select,
      MatchJSON.number,MatchJSON.lit,MatchJSON.quoted,MatchJSON.quote,MatchRelA4BaseReport.assumptionTexts,MatchRelA4PrettyJson.separate,
      Bool.false_eq_true,↓reduceIte,List.nil_append,List.append_nil,List.append_assoc,List.cons_append]
    rfl

open MatchRelA4PrettyFormatter (pinnedPlan writeChunks compiled_render)
open MatchRelA4Numeric (render render_numeric_exact)

def chunks {mir cli : String} (_ : Image mir cli) (f : AuxRoute.ReportFields) : Option (List Text) :=
  (report f).bind fun value => (render pinnedPlan 8 ⟨0,false⟩ value).map Prod.snd

def serialize {mir cli : String} (im : Image mir cli) (write : JsonOut.Write)
    (f : AuxRoute.ReportFields) : Except String String := do
  let some parts := chunks im f | .error "invalid relation report serialization input"
  let bytes ← writeChunks write ByteArray.empty parts
  match String.fromUTF8? bytes with
  | some text => .ok text
  | none => .error "invalid UTF-8 in serializer output"

theorem chunks_of_draft {mir cli : String} (im : Image mir cli)
    (f : AuxRoute.ReportFields) (draftText : String) (reached : draft im f = some draftText) :
    ∃ parts, chunks im f = some parts ∧ String.ofList parts.flatten = draftText := by
  cases h : report f with
  | none => simp [draft,h] at reached
  | some value =>
    obtain ⟨_,parts,computed,flatten⟩ := compiled_render 8 ⟨0,false⟩ value (by decide)
    rw [MatchRelA4SerdeWriter.pretty_writer_exact] at flatten
    refine ⟨parts,?_,?_⟩
    · simp only [chunks,h,Option.bind_some,render_numeric_exact,computed,Option.map_some]
    · rw [flatten]
      exact Option.some.inj (by simpa only [draft,h,Option.map_some,Function.comp_apply] using reached)

theorem serializer_writes {mir cli : String} (im : Image mir cli)
    (f : AuxRoute.ReportFields) (write : JsonOut.Write) (parts : List Text)
    (computed : chunks im f = some parts) (writes : JsonOut.Writes write ByteArray.empty parts) :
    serialize im write f = .ok (String.ofList parts.flatten) := by
  simp only [serialize,computed,Bind.bind,Except.bind,
    JsonOut.writes_result _ _ _ writes,ByteArray.empty_append]
  have round : String.fromUTF8? (MatchCLI.utf parts.flatten) = some (String.ofList parts.flatten) :=
    (MatchJSON.utf8_iff ..).mpr rfl
  rw [round]

theorem serializer_collect {mir cli : String} (im : Image mir cli)
    (f : AuxRoute.ReportFields) (text : String) (reached : draft im f = some text) :
    serialize im JsonOut.collect f = .ok text := by
  obtain ⟨parts,computed,flat⟩ := chunks_of_draft im f text reached
  rw [serializer_writes im f JsonOut.collect parts computed (JsonOut.writes_collect _ _),flat]

/-- Erroring chunks terminate the ordered serialization without building
a successful String result. Prefix writes are the actual sink states. -/
theorem serializer_write_residual {mir cli : String} (im : Image mir cli)
    (f : AuxRoute.ReportFields) (write : JsonOut.Write)
    (done pending : List Text) (part : Text) (mid : ByteArray) (msg : String)
    (computed : chunks im f = some (done ++ part :: pending))
    (before : writeChunks write ByteArray.empty done = .ok mid)
    (failed : write mid part = .error msg) :
    serialize im write f = .error msg := by
  simp only [serialize,computed,Bind.bind,Except.bind,
    JsonOut.write_fail _ _ _ _ _ _ _ before failed]

end RegexRel.SourceRelation.Checked.RenderDerive
