module

public import RegexRel.SourceRelation.Checked.CommandPin
public import RegexRel.SourceRelation.Checked.SidedFrames
public import RegexRel.SourceMatch.Trust.WitnessReplay13
public import RegexRel.SourceMatch.Trust.EnumCallers13

/-! The replay and enum caller projections use the actual command
certificate, and the forward byte-cursor interpreter comes from its
existing common captured frame. No independent replay bit or independently
selected enum tag is introduced by this adapter. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CommandWitness13

open SourceMatch SourceMatch.Trust
open RustNfaArena (Nfa Resources)
open MatchReportValidation (Verdict claim)
open MatchRelA4Unsupported (ErrorKind)
open MatchCleanup (Validation)

variable {pin : Canonical.Capture}

def forward (c : Command42.Certificate pin) : ForwardMatch.Certificate pin.files.builtin.publicFiles :=
  c.matcher.live.parser.frame.base

theorem capture_exact (c : Command42.Certificate pin) :
    PublicMatchExecution.ImageText (forward c).base.charset = pin.mir :=
  SidedFrames.common_image (pin := pin) c.matcher.live.parser.frame

def decision (c : Command42.Certificate pin) (rs : Resources) (g : Nfa)
    (input : String) (draft : RunReport.Draft) :=
  WitnessReplay13.plan c.semantic.witness c.semantic.enums (forward c) rs g input
    draft.owners (MatchRelA4ValidateRefine.ofRecord draft.record).verdict

theorem decision_exact (c : Command42.Certificate pin) (rs : Resources) (g : Nfa)
    (input : String) (draft : RunReport.Draft) :
    (decision c rs g input draft).result =
      WitnessDispatch13.expected (MatchRelA4ValidateRefine.ofRecord draft.record).verdict
        (WitnessReplay13.observed (forward c) rs g input) :=
  WitnessReplay13.plan_exact _ _ _ _ _ _ _ _

theorem decision_status (c : Command42.Certificate pin) (rs : Resources) (time : Public.Time)
    (g : Nfa) (input : String) (draft : RunReport.Draft) (out : Validation MatchReport.Record)
    (returned : (RunReport.validationPlan (forward c) rs time g input draft).result = some out) :
    (decision c rs g input draft).result = some (WitnessReplay13.statusBit out.status) :=
  WitnessReplay13.validation_status _ _ _ _ _ _ _ _ _ returned

theorem skipped (c : Command42.Certificate pin) (rs : Resources) (g : Nfa)
    (input : String) (draft : RunReport.Draft)
    (unknown : claim (MatchRelA4ValidateRefine.ofRecord draft.record).verdict = none) :
    (decision c rs g input draft).reference = [] :=
  WitnessReplay13.skipped_replay _ _ _ _ _ _ _ _ unknown

theorem orientation_exact (c : Command42.Certificate pin) (o : RegexConfig.Orientation) :
    EnumCallers13.orientationRun c.semantic.enumCallers c.semantic.enums o =
      some (decide (o = .auto), if o = .reversed then 6 else 5) :=
  EnumCallers13.orientation_exact _ _ o

theorem error_exact (c : Command42.Certificate pin) (e : ErrorKind) :
    EnumCallers13.errorRun c.semantic.enumCallers c.semantic.enums e =
      some (if e = .unsupported then 7 else 8) :=
  EnumCallers13.error_exact _ _ e

theorem report_exact (c : Command42.Certificate pin) (v : Verdict) :
    EnumCallers13.reportRun c.semantic.enumCallers c.semantic.enums v =
      some (if v = .no then 13 else 16) :=
  EnumCallers13.report_exact _ _ v

theorem alphabet_exact (c : Command42.Certificate pin) (a : Alphabet) :
    EnumCallers13.alphabetRun c.semantic.enumCallers c.semantic.enums a =
      some (if a = .ascii then 2 else 10) :=
  EnumCallers13.alphabet_exact _ _ a

end RegexRel.SourceRelation.Checked.CommandWitness13
