module

public import RegexRel.SourceMatch.Trust.WitnessDispatch13
public import RegexRel.SourceMatch.Trust.RunReport

/-! The validator decision consumes the actual byte-cursor witness replay
on the prepared arena. Its dispatched operand is the verdict's admitted
numeric tag, and its equality is linked to the status returned by the
existing scheduled report validation, including mismatch. A missing
replay or timing result is not interpreted as a determinate success. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.WitnessReplay13

open LiveBuild (Plan)
open RunReport (Cut Allocation Draft)
open MatchReportValidation (Verdict claim)
open MatchRelA4ValidateDecode (Matches Services Report Error)
open MatchCleanup (Validation)
open RustNfaArena (Nfa Resources)

def dispatch {rows : List String} {parser : ParserBranch12.Image rows}
    (im : WitnessDispatch13.Image rows) (enums : EnumBridge12.Image parser)
    (v : Verdict) (observed : Option Bool) : Option Bool :=
  (enums.verdict.tags.lookup (EnumBridge12.verdictName v)).bind
    (fun tag => WitnessDispatch13.run im.edges.val tag observed)

theorem dispatch_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : WitnessDispatch13.Image rows) (enums : EnumBridge12.Image parser)
    (v : Verdict) (observed : Option Bool) :
    dispatch im enums v observed = WitnessDispatch13.expected v observed :=
  im.exact enums v observed

def observed (c : ForwardMatch.Certificate files) (rs : Resources) (g : Nfa) (input : String) : Option Bool :=
  ((ScalarRoute.executeBytes (ForwardMatch.route c).iter.program (ForwardMatch.methods c)
    g rs.stateSlots input.toUTF8).result.bind MatchRelA4Matches.Result.observe).map (·.exit.bit)

def plan {rows : List String} {parser : ParserBranch12.Image rows}
    (im : WitnessDispatch13.Image rows) (enums : EnumBridge12.Image parser)
    (c : ForwardMatch.Certificate files) (rs : Resources) (g : Nfa)
    (input : String) (owners : List Allocation) (v : Verdict) : Plan Cut Bool :=
  match claim v with
  | none => .done (dispatch im enums v none)
  | some _ => (RunReport.replay (ForwardMatch.route c).iter.program (ForwardMatch.methods c)
      g rs.stateSlots input owners).bind fun actual =>
        .done (dispatch im enums v (some actual))

theorem plan_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : WitnessDispatch13.Image rows) (enums : EnumBridge12.Image parser)
    (c : ForwardMatch.Certificate files) (rs : Resources) (g : Nfa)
    (input : String) (owners : List Allocation) (v : Verdict) :
    (plan im enums c rs g input owners v).result = WitnessDispatch13.expected v (observed c rs g input) := by
  unfold plan
  cases known : claim v with
  | none => simp [Plan.result,dispatch_exact,WitnessDispatch13.expected,known]
  | some b =>
    simp only [Plan.result_bind,RunReport.replay_exact,Plan.result,dispatch_exact]
    change (observed c rs g input).bind
      (fun actual => WitnessDispatch13.expected v (some actual)) = _
    cases observed c rs g input <;> simp [WitnessDispatch13.expected,known]

theorem skipped_replay {rows : List String} {parser : ParserBranch12.Image rows}
    (im : WitnessDispatch13.Image rows) (enums : EnumBridge12.Image parser)
    (c : ForwardMatch.Certificate files) (rs : Resources) (g : Nfa)
    (input : String) (owners : List Allocation) (v : Verdict) (skipped : claim v = none) :
    (plan im enums c rs g input owners v).reference = [] := by
  simp [plan,skipped,Plan.reference]

def statusBit : Except Error Unit → Bool
  | .ok _ => true
  | .error _ => false

theorem finish_status (edit : MatchCleanup.WitnessEdit) (svc : Services)
    (report : Report P) (started : Nat) (out : Validation P)
    (returned : MatchCleanup.finishWitness edit svc report started = some out) :
    out.status = .ok () := by
  unfold MatchCleanup.finishWitness at returned
  cases replaced : MatchCleanup.replaceWitness edit report.witness with
  | none => simp [replaced] at returned
  | some pair =>
    obtain ⟨witness,released⟩ := pair
    simp only [replaced,Bind.bind,Option.bind_some] at returned
    cases elapsed : svc.elapsedMillis started with
    | none => simp [elapsed] at returned
    | some n =>
      simp only [elapsed,Option.bind_some] at returned
      split at returned
      · cases total : svc.refreshTotal {report.timings.phases with validate := n}
          report.timings.renderingMs report.timings.totalMs with
        | none => simp [total] at returned
        | some t =>
          simp [total] at returned
          cases returned
          rfl
      · simp at returned

theorem returned_status {rows : List String} (edit : MatchCleanup.WitnessEdit)
    (branches : ReportBranchCertificate rows) (svc : Services) (report : Report P)
    (g : Nfa) (input : String) (replay : Matches) (out : Validation P)
    (returned : MatchCleanup.validateWitness edit branches replay svc report g input = some out) :
    WitnessDispatch13.expected report.verdict (replay g input) = some (statusBit out.status) := by
  unfold MatchCleanup.validateWitness at returned
  rw [certified_report_dispatch] at returned
  cases known : claim report.verdict with
  | none =>
    simp [known] at returned
    cases returned
    simp [WitnessDispatch13.expected,known,statusBit]
  | some claimed =>
    simp only [known,Option.isSome_some,Nat.reduceEqDiff,↓reduceIte,
      Bind.bind,Option.bind_some] at returned
    cases clock : svc.now with
    | none => simp [clock] at returned
    | some started =>
      simp only [clock,Option.bind_some] at returned
      cases read : replay g input with
      | none => simp [read] at returned
      | some actual =>
        simp only [read,Option.bind_some,certified_report_compare] at returned
        by_cases agrees : actual = claimed
        · simp only [agrees,ite_true] at returned
          rw [finish_status edit svc report started out returned]
          simp [WitnessDispatch13.expected,known,agrees,statusBit]
        · simp [agrees] at returned
          cases returned
          simp [WitnessDispatch13.expected,known,agrees,statusBit]

theorem validation_status {rows : List String} {parser : ParserBranch12.Image rows}
    (im : WitnessDispatch13.Image rows) (enums : EnumBridge12.Image parser)
    (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (g : Nfa) (input : String) (draft : Draft) (out : Validation MatchReport.Record)
    (returned : (RunReport.validationPlan c rs time g input draft).result = some out) :
    (plan im enums c rs g input draft.owners (MatchRelA4ValidateRefine.ofRecord draft.record).verdict).result =
      some (statusBit out.status) := by
  rw [plan_exact]
  rw [RunReport.validation_exact] at returned
  unfold ForwardMatch.validate at returned
  exact returned_status _ _ _ _ g input _ out returned

end RegexRel.SourceMatch.Trust.WitnessReplay13
