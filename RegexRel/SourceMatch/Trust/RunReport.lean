module

public import RegexRel.SourceMatch.Trust.LeafWitnessValidation
public import RegexRel.SourceMatch.Trust.RunReportReplay

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RunReport

open LiveBuild (Plan Phase)
open MatchRelA4Matches (Methods Result)
open MatchRelA4ValidateDecode (Error Report Services)
open MatchRelA4ValidateRefine (ofRecord toRecord)
open MatchReportValidation (claim)
open MatchRelG3RawNfa (NativeConfig)
open MatchCleanup (Validation)
open PublicMatchExecution (Analysis)
open RustNfaArena (Nfa Resources)

def textAllocation (site : Site) (value : String) : Allocation :=
  ⟨site,value.utf8ByteSize⟩

def initialOwners (actual : ForwardMatch.Worker) : List Allocation :=
  let backend := actual.live.report.raw
  (backend.witness.toList.map (textAllocation .backendWitness)) ++
    (backend.relation.toList.map (textAllocation .backendRelation))

def Allocation.isBackend (owner : Allocation) : Bool :=
  owner.site == .backendWitness || owner.site == .backendRelation

def witnessAllocations (raw : MatchReport.RawResult) : List Allocation :=
  let image := MatchRelA4MatchReport.capturedReport
  if (image.branch raw.code).useWitness then
    match raw.witness with
    | none => []
    | some value => [textAllocation .witnessValue value,
        textAllocation .witnessRelation image.relation]
  else []

def baseAllocations (runtime : MatchRelA4BaseReport.Runtime) (id message : String) : List Allocation :=
  let assumptions := match runtime.assumptions with
    | .strings values => ⟨.assumptionTable,24 * values.length⟩ ::
        (values.zipIdx.map fun (value,i) => textAllocation (.assumption i) value)
    | _ => []
  [textAllocation .backendName runtime.name, textAllocation .backendVersion runtime.version,
   textAllocation .backendOrientation runtime.orientation, textAllocation .diagnosticId id,
   textAllocation .diagnosticMessage message] ++ assumptions

structure Draft where
  record : MatchReport.Record
  released : List (Option String)
  owners : List Allocation

def Draft.project (d : Draft) : MatchReport.Record × List (Option String) :=
  (d.record,d.released)

def attach (p : PublicMatchOwnership.Program) (input : String)
    (record : MatchReport.Record) (owners : List Allocation) : Plan Cut Draft :=
  let requests := if record.verdict = .no then [textAllocation .diagnosticInput input] else []
  reserve owners requests fun owned =>
    .done ((PublicMatchOwnership.attach p input record).map fun (result,released) =>
      ⟨result,released,owned⟩)

theorem attach_exact (p : PublicMatchOwnership.Program) (input : String)
    (record : MatchReport.Record) (owners : List Allocation) :
    (attach p input record owners).result.map Draft.project =
      PublicMatchOwnership.attach p input record := by
  simp only [attach, reserve_result, Plan.result]
  cases PublicMatchOwnership.attach p input record with
  | none => rfl
  | some result => cases result; rfl

/-- The certificate has already read the library image. Its metadata
is constant across requests, except for the configuration fields. -/
def resolvedRuntime (cfg : NativeConfig) : Option MatchRelA4BaseReport.Runtime :=
  some (MatchRelA4BaseReport.invocationRuntime cfg.settings .automata .forward)

theorem resolved_exact (c : ForwardMatch.Certificate files) (cfg : NativeConfig) :
    resolvedRuntime cfg = ReportText.runtime c.text cfg :=
  (ReportText.runtime_exact c.text (ForwardMatch.library_image c) cfg).symm

def draft (c : ForwardMatch.Certificate files) (time : Public.Time)
    (caller cfg : NativeConfig) (graph : Nfa) (input : String) (actual : ForwardMatch.Worker) :
    Plan Cut Draft :=
  let backend := actual.live.report
  reserve (initialOwners actual) (witnessAllocations backend.raw) fun witnessOwners =>
    match MatchRelA4MatchReport.executeWitness MatchRelA4MatchReport.capturedReport backend.raw with
    | none => .done none
    | some witness =>
      match resolvedRuntime cfg with
      | none => .done none
      | some values =>
        let args := SourceMatch.Report.baseArgs cfg time.measured graph backend
        let args := {args with witness}
        if (MatchRelA4MatchReport.modelBase args).total < 2^128 then
          -- The public report retains the original timeout, even when the
          -- worker received fewer digits after subtracting the build time.
          reserve witnessOwners (baseAllocations
            {values with assumptions := .strings (ReportText.assumptions c.text caller.settings)}
            args.id args.message) fun owners =>
            match (MatchRelA4BaseReport.runBase MatchRelA4BaseReport.pinnedBase values args).bind
                (MatchRelA4BaseReport.project cfg.settings) with
            | none => .done none
            | some record => attach c.base.diagnostic input record (owners.filter fun o => !o.isBackend)
        else .done none

theorem draft_exact (c : ForwardMatch.Certificate files) (time : Public.Time)
    (caller cfg : NativeConfig) (graph : Nfa) (input : String) (actual : ForwardMatch.Worker) :
    (draft c time caller cfg graph input actual).result.map Draft.project =
      ForwardMatch.draft c cfg time graph input actual actual.live.report := by
  unfold draft ForwardMatch.draft ReportText.draft
  rw [resolved_exact c, ite_eq_left rfl, reserve_result]
  cases witness : MatchRelA4MatchReport.executeWitness MatchRelA4MatchReport.capturedReport
      actual.live.report.raw with
  | none => cases ReportText.runtime c.text cfg <;> rfl
  | some value =>
    cases runtime : ReportText.runtime c.text cfg with
    | none => rfl
    | some values =>
      simp only [Bind.bind, Option.bind_some]
      generalize same : { SourceMatch.Report.baseArgs cfg time.measured graph actual.live.report
        with witness := value } = args
      by_cases room : (MatchRelA4MatchReport.modelBase args).total < 2^128
      · rw [ite_eq_left room, reserve_result]
        cases made : (MatchRelA4BaseReport.runBase MatchRelA4BaseReport.pinnedBase values args).bind
            (MatchRelA4BaseReport.project cfg.settings) with
        | none => rfl
        | some record => apply attach_exact
      · rw [ite_eq_right room, MatchRelA4BaseReport.base_report_exact, ite_eq_right room]
        rfl

def mismatchBytes (svc : Services) (input : String) (claimed actual : Bool) : Nat :=
  let template := LeafWitnessValidation.canonical.message
  template.beforeSubject.utf8ByteSize + (svc.debugInput input).utf8ByteSize +
    template.beforeClaim.utf8ByteSize + (toString claimed).utf8ByteSize +
    template.beforeObserved.utf8ByteSize + (toString actual).utf8ByteSize

theorem mismatch_bytes (svc : Services) (input : String) (claimed actual : Bool) :
    mismatchBytes svc input claimed actual =
      match MatchRelA4ValidateRefine.mismatch svc input claimed actual with
      | .internal message => message.utf8ByteSize := by
  simp only [mismatchBytes, LeafWitnessValidation.canonical, MatchRelA4ValidateRefine.mismatch,
    String.utf8ByteSize_append]

def finishValidation {rows : List String} (edit : MatchCleanup.WitnessEdit)
    (branches : ReportBranchCertificate rows) (svc : Services) (report : Report P)
    (graph : Nfa) (input : String) (claimed actual : Bool) (owners : List Allocation) :
    Plan Cut (Validation P) :=
  let request :=
    if actual = claimed then
      if report.witness.isSome then [textAllocation .replacementRelation edit.relation] else []
    else [⟨.mismatchText,mismatchBytes svc input claimed actual⟩]
  reserve owners request fun _ =>
    .done ((LeafWitnessValidation.run edit branches (fun _ _ => some actual) svc report graph input).map
      LeafWitnessValidation.Receipt.result)

def validateWith {rows : List String} (edit : MatchCleanup.WitnessEdit)
    (branches : ReportBranchCertificate rows) (replayPlan : Unit → Plan Cut Bool)
    (svc : Services) (report : Report P) (graph : Nfa) (input : String)
    (owners : List Allocation) : Plan Cut (Validation P) :=
  match claim report.verdict with
  | none => .done (some ⟨report,.ok (),[]⟩)
  | some claimed =>
    match svc.now with
    | none => .done none
    | some _ => (replayPlan ()).bind fun actual =>
      finishValidation edit branches svc report graph input claimed actual owners

theorem skipped_replay {rows : List String} (edit : MatchCleanup.WitnessEdit)
    (branches : ReportBranchCertificate rows) (replayPlan : Unit → Plan Cut Bool)
    (svc : Services) (report : Report P) (graph : Nfa) (input : String) (owners : List Allocation)
    (skipped : claim report.verdict = none) :
    (validateWith edit branches replayPlan svc report graph input owners).reference = [] := by
  simp only [validateWith, skipped, Plan.reference]

theorem validate_with_exact {rows : List String} (edit : MatchCleanup.WitnessEdit)
    (branches : ReportBranchCertificate rows) (replayPlan : Unit → Plan Cut Bool)
    (svc : Services) (report : Report P) (graph : Nfa) (input : String)
    (owners : List Allocation) :
    (validateWith edit branches replayPlan svc report graph input owners).result =
      MatchCleanup.validateWitness edit branches (fun _ _ => (replayPlan ()).result) svc report graph input := by
  rw [validateWith, MatchCleanup.validateWitness, certified_report_dispatch]
  cases known : claim report.verdict with
  | none => rfl
  | some claimed =>
    cases start : svc.now with
    | none => rfl
    | some started =>
      simp only [Plan.result_bind, finishValidation, reserve_result, Plan.result,
        LeafWitnessValidation.run_exact, MatchCleanup.validateWitness, certified_report_dispatch, known,
        start, Option.isSome_some, ↓reduceIte, Nat.reduceEqDiff, Bind.bind, Option.bind_some]

def validationPlan (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (graph : Nfa) (input : String) (d : Draft) : Plan Cut (Validation MatchReport.Record) :=
  let capture := (ForwardMatch.route c).base.shared.outer.core.exec.base.report
  validateWith c.base.witness capture.report
    (fun _ => replay (ForwardMatch.route c).iter.program (ForwardMatch.methods c) graph rs.stateSlots input d.owners)
    -- The refresh service is already certified. Supplying the reduced
    -- service avoids rebuilding 80,854 MIR rows on every validation.
    (MatchRelA4ValidateRefine.recordServices MatchRelG3Diagnostic.debugString time.measured.validationMs)
    (ofRecord d.record) graph input d.owners

theorem validator_replay_congr {rows : List String} (edit : MatchCleanup.WitnessEdit)
    (branches : ReportBranchCertificate rows) (svc : Services) (report : Report P)
    (graph : Nfa) (input : String) (a b : MatchRelA4ValidateDecode.Matches)
    (same : a graph input = b graph input) :
    MatchCleanup.validateWitness edit branches a svc report graph input =
      MatchCleanup.validateWitness edit branches b svc report graph input := by
  unfold MatchCleanup.validateWitness
  rw [same]

theorem validation_exact (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (graph : Nfa) (input : String) (d : Draft) :
    (validationPlan c rs time graph input d).result =
      ForwardMatch.validate c rs time graph input d.record := by
  rw [validationPlan, validate_with_exact]
  simp only [ForwardMatch.validate, certified_report_services]
  apply validator_replay_congr
  exact replay_exact _ _ _ _ _ _

def untracked (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (caller cfg : NativeConfig) (graph : Nfa) (input : String) (actual : ForwardMatch.Worker) :
    Plan Cut Analysis :=
  (draft c time caller cfg graph input actual).bind fun d =>
    (validationPlan c rs time graph input d).mapValue fun updated =>
      ⟨actual,toRecord updated.report,updated.status,d.released,updated.released⟩

def plan (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (caller cfg : NativeConfig) (graph : Nfa) (input : String) (actual : ForwardMatch.Worker) :
    Plan Cut Analysis :=
  track (initialOwners actual) (untracked c rs time caller cfg graph input actual)

theorem live_owners (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (caller cfg : NativeConfig) (graph : Nfa) (input : String) (actual : ForwardMatch.Worker)
    {deny : Cut → Bool} {paid : List Cut} {cut : Cut}
    (stopped : (plan c rs time caller cfg graph input actual).run deny = ⟨paid,.error (.denied cut)⟩) :
    paid.foldl Cut.applyOwners (initialOwners actual) = cut.owners :=
  tracked_owners stopped

theorem result_exact (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (caller cfg : NativeConfig) (graph : Nfa) (input : String) (actual : ForwardMatch.Worker) :
    (plan c rs time caller cfg graph input actual).result = (do
      let (record,released) ← ForwardMatch.draft c cfg time graph input actual actual.live.report
      let updated ← ForwardMatch.validate c rs time graph input record
      return ⟨actual,toRecord updated.report,updated.status,released,updated.released⟩) := by
  simp only [plan, track_result, untracked, Plan.result_bind, Plan.result_mapValue, validation_exact,
    ← draft_exact c time caller cfg graph input actual]
  cases (draft c time caller cfg graph input actual).result with
  | none => rfl
  | some d =>
    change Option.map _ (ForwardMatch.validate c rs time graph input d.record) =
      (ForwardMatch.validate c rs time graph input d.record).bind _
    cases ForwardMatch.validate c rs time graph input d.record <;> rfl

theorem mismatch_retains {rows : List String} (edit : MatchCleanup.WitnessEdit)
    (branches : ReportBranchCertificate rows) (replayPlan : Unit → Plan Cut Bool)
    (svc : Services) (report : Report P) (graph : Nfa) (input : String)
    (owners : List Allocation) (claimed actual : Bool) (started : Nat)
    (verdict : claim report.verdict = some claimed) (now : svc.now = some started)
    (observed : (replayPlan ()).result = some actual) (different : actual ≠ claimed) :
    (validateWith edit branches replayPlan svc report graph input owners).result =
      some ⟨report,.error (MatchRelA4ValidateRefine.mismatch svc input claimed actual),[]⟩ := by
  rw [validate_with_exact, ← LeafWitnessValidation.run_exact,
    LeafWitnessValidation.mismatch_retains edit branches (fun _ _ => (replayPlan ()).result)
      svc report graph input claimed actual started verdict now observed different]
  rfl

theorem timing_refresh {mir : String} {edit : MatchCleanup.WitnessEdit}
    (editBound : MatchCleanup.decodeWitness mir = some edit)
    (branches : ReportBranchCertificate (Artifact.rows mir))
    (clock : TimingCertificate (Artifact.rows mir))
    (replayPlan : Unit → Plan Cut Bool) (debug : String → String) (elapsed : Nat)
    (report : Report P) (graph : Nfa) (input : String) (owners : List Allocation)
    (claimed : Bool) (verdict : claim report.verdict = some claimed)
    (observed : (replayPlan ()).result = some claimed) (fits : elapsed < 2^128)
    (totalFits : MatchJSON.sum {report.timings.phases with validate := elapsed}
      report.timings.renderingMs < 2^128) :
    let phases := {report.timings.phases with validate := elapsed}
    (validateWith edit branches replayPlan (reportServicesFromTimings clock debug elapsed)
        report graph input owners).result =
      some ⟨report.finishUpdate "in_language" elapsed
        (MatchJSON.sum phases report.timings.renderingMs),.ok (),
        report.witness.toList.map MatchReportValidation.Witness.relation⟩ := by
  dsimp only
  rw [validate_with_exact, certified_report_services]
  apply MatchCleanup.agreed_releases editBound branches (fun _ _ => (replayPlan ()).result)
    _ report graph input claimed 0 elapsed _ verdict rfl observed rfl fits
  change MatchRelA4ReportLeaves.refreshTotal {report.timings.phases with validate := elapsed}
    report.timings.renderingMs report.timings.totalMs = _
  rw [MatchRelA4ReportLeaves.refresh_total_exact, ite_eq_left totalFits]

def finish (p : MatchCleanup.Program) (tree : RustParserRecursive.Parsed) (graph : Nfa)
    (analyzed : Plan Cut Analysis) : Plan Cut (Except MatchRelG3CliControl.AnalysisError MatchRelG3Lift.Out × List MatchRelG3Analyze.Cleanup) :=
  analyzed.bind fun analysis =>
    .done (MatchCleanup.finish p tree graph analysis.report analysis.validation)

theorem finish_exact (p : MatchCleanup.Program) (tree : RustParserRecursive.Parsed) (graph : Nfa)
    (analyzed : Plan Cut Analysis) :
    (finish p tree graph analyzed).result =
      analyzed.result.bind (fun a => MatchCleanup.finish p tree graph a.report a.validation) := by
  rw [finish, Plan.result_bind]
  rfl

end RegexRel.SourceMatch.Trust.RunReport
