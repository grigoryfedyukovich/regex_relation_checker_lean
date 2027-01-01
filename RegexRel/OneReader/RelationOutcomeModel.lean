import RegexRel.OneReader.RelationOutcomeExact
import RegexRel.SourceRelation.Checked.OutcomeReport

/-! Tie the complete new one-reader report constructors back to the existing
source-relation model on the same prepared graphs and backend report.
The constructor does not assume the renderer's record or its success. -/
namespace RegexRel.OneReader.RelationOutcome
open RustSearchMachine (Query ProductQuery)
open RustNfaBackend (BackendReport)
open RegexAbsenceCertificate (Prepared)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4MatchReport (modelBase)
open MatchJSON (Settings Phases)
open MatchRelA4ReportLeaves (timingFields)
open RegexRel.SourceRelation.Checked
open RegexRel.SourceRelation
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def aligned : RelationModel.Request → Query → Prop
  | .empty _, .single _ => True
  | .pair k .., .product j .. => k = j
  | _,_ => False

def fromSource (cfg : Settings) (built : Prepared) (out : BackendReport) (times : Phases) : Request :=
  ⟨built.query,AuxRoute.outcome out times,cfg,times.parse,times.build⟩

theorem source_input (x : RelationModel.Request) (cfg : Settings) (built : Prepared)
    (out : BackendReport) (times : Phases) (align : aligned x built.query) :
    baseInput (fromSource cfg built out times) =
      {AuxRoute.arguments (Rendering.diagnostic x out) cfg built out times (OutcomeReport.expectedWitness x out)
        with verdict := OutcomeReport.verdict x out} := by
  rcases out with ⟨stop,answer,word,rel,n,m⟩
  cases x
  case empty pattern =>
    cases h : built.query
    · cases stop <;> cases word <;>
        simp [baseInput,fromSource,AuxRoute.arguments,AuxRoute.outcome,OutcomeReport.verdict,OutcomeReport.expectedWitness,
          OutcomeReport.found,OutcomeReport.Code.initialRelation,Rendering.diagnostic,Rendering.sizes,
          h,sizes,verdict,diagnostic,witness,witnessRelation]
    · simp [aligned,h] at align
  case pair k left right =>
    cases h : built.query
    · simp [aligned,h] at align
    · rename_i j g g'
      have equal : k = j := by simpa [aligned,h] using align
      subst j
      cases k <;> cases stop <;> cases word <;>
        simp [baseInput,fromSource,AuxRoute.arguments,AuxRoute.outcome,OutcomeReport.verdict,OutcomeReport.expectedWitness,
          OutcomeReport.found,OutcomeReport.Code.initialRelation,OutcomeReport.expected,Rendering.diagnostic,Rendering.sizes,
          h,sizes,verdict,diagnostic,witness,witnessRelation]

def queryTag : String → Val
  | "empty" => .node "Empty" []
  | "overlap" => .node "Overlap" []
  | "includes" => .node "Includes" []
  | "equivalent" => .node "Equivalent" []
  | _ => .released

theorem query_exact (x : RelationModel.Request) (q : Query) (align : aligned x q) :
    queryValue q = queryTag (Rendering.name x) := by
  cases x with
  | empty pattern =>
    cases q with
    | single _ => rfl
    | product _ _ _ => contradiction
  | pair k left right =>
    cases q with
    | single _ => contradiction
    | product j _ _ =>
      change k = j at align
      subst j
      cases k <;> rfl


def encodeFields (f : AuxRoute.ReportFields) : Val :=
  .node "Report" [.str f.schema,.str f.tool,
    .node "BackendInfo" [.str f.backend.name,.str f.backend.version,.str f.backend.orientation,.node "None" []],
    queryTag f.query,BaseReport.verdictValue f.verdict,BaseReport.optionValue ReportHelpers.encodeWitness f.witness,
    .node "Diagnostic" [.str f.diagnostic.1,.str f.diagnostic.2,.node "None" [],.node "None" [],
      .node "slice" (f.assumptions.map .str)],
    .node "Statistics" [.nat f.counts.1,BaseReport.optionValue .nat f.counts.2.1,.nat f.counts.2.2.1,
      .nat f.counts.2.2.2,.nat f.limits.1,.nat f.limits.2.1,BaseReport.alphabetValue f.limits.2.2,
      .node "Timings" (f.baseTimings.map .nat)],
    .node "Semantics" [.str f.semantics.1,.str f.backend.witnessOrder,.str f.semantics.2.1,
      .bool f.semantics.2.2.1,.bool f.semantics.2.2.2]]

theorem encoded_model (r : Runtime) (enc : Value → Val) (x : RelationModel.Request)
    (cfg : Settings) (built : Prepared) (out : BackendReport) (times : Phases)
    (align : aligned x built.query) (metaFits : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg) :
    let q := fromSource cfg built out times
    put (queryValue q.task) (BaseReport.encodeRecord r enc .«match» (sizes q.task).2 (modelBase (baseInput q))) [3] =
      some (encodeFields (OutcomeReport.model x cfg built out times)) := by
  have inputs := source_input x cfg built out times align
  have assumptions := ReportAssumptionsAdapter.runtime_value runtime
  have query := query_exact x built.query align
  have counts : sizes built.query = Rendering.sizes built := by cases built; rfl
  dsimp only [fromSource]
  change put (queryValue built.query) (BaseReport.encodeRecord r enc .«match» (sizes built.query).2
      (modelBase (baseInput (fromSource cfg built out times)))) [3] = _
  rw [inputs,query,counts,BaseReport.encodeRecord,metaFits.name,metaFits.version,metaFits.orientation,metaFits.selection,
    metaFits.witness,assumptions]
  simp [encodeFields,OutcomeReport.model,AuxRoute.model,AuxRoute.expectedBackend,AuxRoute.arguments,modelBase,
    AuxRoute.outcome,MatchReport.basePhases,MatchJSON.sum,AuxRoute.baseTotal,timingFields,
    ReportAssumptionsAdapter.vector,Refresh.timings,put,BaseReport.optionValue]

/-- End-to-end report result on the existing typed source relation packets.
No result success or source-renderer Record is a premise. The complete
actual 28- or 13-block constructor and nested actual base report run. -/
theorem source_model {img} (r : Runtime) (enc : Value → Val) (x : RelationModel.Request)
    (cfg : Settings) (built : Prepared) (out : BackendReport) (times : Phases)
    (align : aligned x built.query) (gate : admitted img built.query = true)
    (metaFits : ReportBackendMetadata.Fits r enc) (fit : ReportAssumptions.WordFit cfg)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg)
    (widths : BaseReport.WordInputs (baseInput (fromSource cfg built out times))) :
    invoke img r enc (fromSource cfg built out times) =
      if AuxRoute.baseTotal times < 2^128 then some (encodeFields (OutcomeReport.model x cfg built out times))
        else none := by
  rw [exact_model r enc (fromSource cfg built out times) gate metaFits fit runtime widths]
  have total : (modelBase (baseInput (fromSource cfg built out times))).total = AuxRoute.baseTotal times := by
    simp [modelBase,baseInput,fromSource,AuxRoute.outcome,MatchReport.basePhases,MatchJSON.sum,AuxRoute.baseTotal]
  rw [total,encoded_model r enc x cfg built out times align metaFits runtime]

end RegexRel.OneReader.RelationOutcome
