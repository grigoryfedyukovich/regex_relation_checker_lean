module

public import RegexRel.SourceMatch.Parse
public import RegexRel.MatchRelB2MirSafety

/-!
# Total parse classification

Admission refers to the independent grammar over Unicode scalars.
Failures retain the emitted diagnostic, including its public byte range.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError rejectionError)
open RustParserRecursive (Parsed)
open MatchRelB2MirFaultSpans (SourceLocation)
open MatchRelB2MirSyntaxBudget (treeSize)
open RegexSourceLanguage (TextAdmission PatternLanguage)

namespace Parse

theorem run_error (cfg : NativeConfig) (pattern : String) (e : FrontendError) :
    run cfg pattern = .error e ↔
      ∃ f, ParserSites.parse cfg.policy pattern = .error f ∧ rejectionError f.report = e := by
  rw [run_exact]
  cases ParserSites.parse cfg.policy pattern <;> simp

theorem checked (cfg : NativeConfig) (pattern : String) (tree : Parsed) :
    run cfg pattern = .ok tree ↔ RustParserAnchors.checkedWhole cfg.policy pattern = .ok tree :=
  (run_ok ..).trans (ParserSites.parse_ok ..)

theorem admitted (cfg : NativeConfig) (pattern : String) :
    TextAdmission cfg.policy pattern.toList ↔ ∃ tree, run cfg pattern = .ok tree :=
  (RustParserComplete.admitted_iff_success ..).trans (exists_congr fun _ => (checked ..).symm)

structure Accepted (cfg : NativeConfig) (pattern : String) (tree : Parsed) : Prop where
  grammar : TextAdmission cfg.policy pattern.toList
  consumed : tree.next = pattern.toList.length
  boundaries : RustParserSound.AllSpans pattern tree.expr
  bounded : RustNfaCompile.SourceAdmissible cfg.policy.wordMax tree.expr
  anchors : RustParserAnchors.Admitted tree.expr
  language : tree.expr.denote = PatternLanguage cfg.policy pattern.toList
  nodes : (treeSize tree.expr).nodes ≤ pattern.toList.length + 2
  depth : 3 * (treeSize tree.expr).repeatDepth ≤ pattern.toList.length + 1

theorem on_success (cfg : NativeConfig) (pattern : String) (tree : Parsed)
    (ran : run cfg pattern = .ok tree) : Accepted cfg pattern tree := by
  have parsed := (run_ok ..).mp ran
  have positive : 1 ≤ cfg.policy.wordMax := by
    change 1 ≤ MatchRelG3CliEndpoint.wordMax
    decide
  obtain ⟨eof, spans, bounded, meaning⟩ := ParserSites.sound _ _ _ positive cfg.repeat_fits parsed
  obtain ⟨size, depth⟩ := MatchRelB2MirSyntaxBudget.parsed_budget _ _ _ ((checked ..).mp ran)
  have lower := (lowered MatchRelB2MirEndpoint.defaultAddress cfg pattern).symm.trans
    ((execute_exact ..).trans parsed)
  exact ⟨(admitted ..).mpr ⟨tree, ran⟩, eof, spans, bounded,
    MatchRelB2MirAnchorWalk.checked_admitted _ _ _ _ lower, meaning, size, depth⟩

/-- The emitted payload is compared field by field, so a wrong hint,
incorrect kind, or cursor substituted for a report range is observable. -/
def Fields (report : MatchCLI.Rejection) (e : FrontendError) : Prop :=
  e.location = MatchCLI.locationOf report ∧ e.message = MatchCLI.messageOf report ∧
  e.hint = some (MatchCLI.guidance report) ∧
  match report with
  | .invalid _ => e.kind = .syntax
  | .declined _ => e.kind = .unsupported

theorem fields_exact (report : MatchCLI.Rejection) : Fields report (rejectionError report) := by
  cases report <;> exact ⟨rfl, rfl, rfl, rfl⟩

structure Rejected (cfg : NativeConfig) (pattern : String) (e : FrontendError) : Prop where
  grammar : ¬TextAdmission cfg.policy pattern.toList
  source : ∃ f, ParserSites.parse cfg.policy pattern = .error f ∧
    ParserSites.Origin f.report ∧ Fields f.report e
  boundaries : SourceLocation pattern e.location
  bounds : e.location.start ≤ pattern.utf8ByteSize ∧ e.location.stop ≤ pattern.utf8ByteSize

theorem on_failure (cfg : NativeConfig) (pattern : String) (e : FrontendError)
    (ran : run cfg pattern = .error e) : Rejected cfg pattern e := by
  have outside : ¬TextAdmission cfg.policy pattern.toList := by
    intro h
    obtain ⟨tree, accepted⟩ := (admitted ..).mp h
    rw [ran] at accepted
    contradiction
  obtain ⟨f, failed, rfl⟩ := (run_error ..).mp ran
  have fields := fields_exact f.report
  have loc := MatchRelB2MirFaultSpans.parse_fault_location _ _ _ failed
  rw [← fields.1] at loc
  exact ⟨outside, ⟨f, failed, ParserSites.parse_source _ _ f failed, fields⟩, loc,
    MatchRelB2MirFaultSpans.location_bounds _ _ loc⟩

theorem rejected_iff (cfg : NativeConfig) (pattern : String) :
    (∃ e, run cfg pattern = .error e) ↔ ¬TextAdmission cfg.policy pattern.toList := by
  constructor
  · rintro ⟨e, h⟩
    exact (on_failure _ _ _ h).grammar
  · intro outside
    cases h : run cfg pattern with
    | error e => exact ⟨e, rfl⟩
    | ok tree => exact (outside (on_success _ _ _ h).grammar).elim

end Parse

/-- Total at every native repeat limit, including zero. Only a successful
return transfers a syntax tree to the subsequent graph construction. -/
theorem parse_source_classification (cfg : NativeConfig) (pattern : String) :
    (∃ tree, Parse.run cfg pattern = .ok tree ∧ Parse.Accepted cfg pattern tree) ∨
    (∃ e, Parse.run cfg pattern = .error e ∧ e.kind = .syntax ∧ Parse.Rejected cfg pattern e) ∨
    (∃ e, Parse.run cfg pattern = .error e ∧ e.kind = .unsupported ∧ Parse.Rejected cfg pattern e) := by
  cases h : Parse.run cfg pattern with
  | ok tree => exact .inl ⟨tree, rfl, Parse.on_success _ _ _ h⟩
  | error e =>
    have rejected := Parse.on_failure _ _ _ h
    cases k : e.kind with
    | «syntax» => exact .inr (.inl ⟨e, rfl, k, rejected⟩)
    | unsupported => exact .inr (.inr ⟨e, rfl, k, rejected⟩)

end RegexRel.SourceMatch
