module

public import RegexRel.SourceRelation.Checked.CommandReport
public import RegexRel.SourceRelation.Checked.Relation42
public import RegexRel.SourceMatch.Trust.Match42

/-!
Populate the report at the command boundary. Syntax errors skip rendering.
Unsupported syntax and a failed construction are normal reports, with
different clocks from a completed worker. All three use the same metadata.
-/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open MatchRelA4ReportLeaves (timingFields)
open MatchRelA4BaseReport (assumptionStrings)
open MatchJSON (Phases)

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

inductive Draft where
  | diagnostic (error : FrontendError)
  | report (value : RenderReport) (span : Clock.Span)

def baseFields (s : MatchJSON.Settings) (query : String) (status : MatchCLI.Status)
    (evidence : Option MatchReport.Evidence) (detail : String × String)
    (counts : Nat × Option Nat × Nat × Nat) (phases : Phases) : AuxRoute.ReportFields :=
  ⟨"1","0.1.2",AuxRoute.expectedBackend,query,status,evidence,detail,
    assumptionStrings s,counts,(s.cap,s.timeout,s.ascii),
    timingFields phases 0 (MatchJSON.sum phases 0),
    ("full_string","ascii_defined",s.dotNewline,false)⟩

def matchFields (r : MatchReport.Record) : RenderReport :=
  let fields := baseFields r.cfg "match" r.verdict r.witness (r.id,r.detail)
    (r.counters.left,none,r.counters.visited,r.counters.generated) r.phases
  ⟨{ fields with baseTimings := timingFields r.phases 0 r.total }, r.input, none⟩

def unsupportedFields (cfg : NativeConfig) (query : String) (side : Side)
    (error : FrontendError) (parseMs : Nat) : RenderReport :=
  ⟨baseFields cfg.settings query .unsupported none ("RR_UNSUPPORTED",error.message)
    (0,none,0,0) ⟨parseMs,0,0,0,0⟩, some (Diagnostics.sideName side), some error⟩

def buildMessage (code : String) : String :=
  if code = "RR_BUILD_TIMEOUT" then "automata construction reached the configured timeout"
  else if code = "RR_BUILD_DEPTH_LIMIT" then "automata construction reached the AST nesting limit"
  else "automata construction reached the NFA state limit"

def buildFields (cfg : NativeConfig) (query : String) (r : Guarded.BuildReport)
    (parseMs buildMs : Nat) : RenderReport :=
  let late := r.code = "RR_BUILD_TIMEOUT"
  ⟨baseFields cfg.settings query .unknown none (r.code,buildMessage r.code)
    (r.sizes.left,r.sizes.right,0,0) ⟨parseMs,if late then buildMs else 0,0,0,0⟩,
    some (Diagnostics.sideName (Relation42.side r.label)), none⟩

theorem build_fields (cfg : NativeConfig) (query : String) (r : Guarded.Refusal)
    (parsed built : Nat) :
    let v := buildFields cfg query (Guarded.reportOf r) parsed built
    let duration := match r.reason with
      | .timeout => built
      | .size _ => 0
    v.fields.verdict = .unknown ∧ v.fields.witness = none ∧
    v.fields.counts = (r.sizes.left,r.sizes.right,0,0) ∧
    v.fields.baseTimings = [parsed,duration,0,0,0,0,parsed + duration] ∧
    v.input = some (Diagnostics.sideName (Relation42.side r.label)) ∧ v.error = none := by
  rcases r with ⟨side, (why|_), sizes⟩
  · cases why <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem match_fields (r : MatchReport.Record) :
    (matchFields r).fields.witness = r.witness ∧ (matchFields r).input = r.input ∧
    (matchFields r).fields.baseTimings = timingFields r.phases 0 r.total ∧
    (matchFields r).fields.verdict = r.verdict := ⟨rfl,rfl,rfl,rfl⟩

/-- The only possible worker record on a completed Match execution is the
checked one. Do not manufacture a report from an internal error. -/
def matchDraft (cfg : NativeConfig) (time : Public.Time) (span : Clock.Span) :
    Match42.Reply → Option Draft
  | .parse e =>
    if e.kind = .unsupported then
      some (.report (unsupportedFields cfg "match" .regex e time.measured.parsingMs) span)
    else some (.diagnostic e)
  | .build r =>
    some (.report (buildFields cfg "match" r time.measured.parsingMs time.measured.buildMs) span)
  | .worker (some (.ok (.inl r),[.graph,.expression])) => some (.report (matchFields r) span)
  | .worker _ => none

theorem matchDraft_complete {cfg : NativeConfig} {time : Public.Time}
    {text input : String} {reply : Match42.Reply} (span : Clock.Span)
    (ok : Match42.Decision cfg text input time reply) :
    ∃ draft, matchDraft cfg time span reply = some draft := by
  cases ok with
  | parse e _ => by_cases h : e.kind = .unsupported <;> simp [matchDraft,h]
  | build => exact ⟨_,rfl⟩
  | worker => exact ⟨_,rfl⟩

def relationDraft (cfg : NativeConfig) (x : RelationModel.Request) (t : Relation42.Time)
    (span : Clock.Span) : Relation42.Outcome → Draft
  | .diagnostic (.input _ e) => .diagnostic e
  | .diagnostic (.unsupported side e) =>
    .report (unsupportedFields cfg (Rendering.name x) side e t.frontend.parsing.millis) span
  | .refused r =>
    .report (buildFields cfg (Rendering.name x) r t.frontend.parsing.millis t.buildMillis) span
  | .report _ fields => .report ⟨fields,none,none⟩ span

theorem relation_witness (cfg : NativeConfig) (x : RelationModel.Request)
    (b : RegexAbsenceCertificate.Prepared) (reply : RustNfaBackend.BackendReport) (phases : Phases) :
    let f := ReportReturn.measuredFields x cfg.settings b reply phases
    f.witness.map (·.value) = reply.witness ∧ f.baseTimings =
      timingFields phases 0 (MatchJSON.sum phases 0) := by
  constructor
  · simp only [ReportReturn.measuredFields,Option.map_map]
    cases reply.witness <;> rfl
  · rfl

end RegexRel.SourceRelation.Checked.Command42
