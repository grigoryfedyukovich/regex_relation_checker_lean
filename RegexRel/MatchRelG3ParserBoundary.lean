module

public import RegexRel.MatchRelG2T17
public import RegexRel.MatchRelB2Controls

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchCLI (Location SyntaxError Process place locationOf syntaxBytes)
open MatchConfig (request)
open MatchRelG2.Controls (config fixture ext selection samples)
open MatchRelF3 (runConfiguredJson selectedRun)

def unterminatedRepeat : SyntaxError :=
  ⟨place ⟨1, 3⟩, "unterminated repetition", .general⟩

def unterminatedFault : ParserSites.Fault :=
  ⟨⟨.malformedCount, ⟨3, 3⟩⟩, .invalid unterminatedRepeat⟩

set_option maxRecDepth 4096 in
/-- The legacy parser's EOF cursor span and the pinned public diagnostic span
    are separate fields. The actual user-facing failure reports the full
    unterminated quantifier, starting at the opening brace. -/
theorem unterminated_repeat_boundary :
    let q := request (fixture "a{2") config
    ParserSites.parse q.policy q.pattern = .error unterminatedFault ∧
      RustParserAnchors.checkedWhole q.policy q.pattern = .error ⟨.malformedCount, ⟨3, 3⟩⟩ ∧
      locationOf unterminatedFault.report = place ⟨1, 3⟩ ∧
      locationOf unterminatedFault.report ≠ place unterminatedFault.raw.span ∧
      ParserSites.Origin unterminatedFault.report := by
  dsimp only
  have parsed :
      ParserSites.parse (request (fixture "a{2") config).policy "a{2" = .error unterminatedFault := by cbv
  have raw := (ParserSites.parse_eq (request (fixture "a{2") config).policy "a{2").symm.trans
    (congrArg ParserSites.forget parsed)
  exact ⟨parsed, raw, rfl, by decide +kernel, ParserSites.parse_source _ _ _ parsed⟩

theorem unterminated_repeat_process :
    let job := fixture "a{2"
    let expected : Process := ⟨2, ByteArray.empty, syntaxBytes unterminatedRepeat⟩
    runConfiguredJson ext job selection samples = .ok expected ∧
      MatchArena.runDirect ext job (selectedRun selection samples) = some expected := by
  have started : MatchConfig.startup ext (fixture "a{2") = .ok (config, ByteArray.empty) :=
    (MatchConfig.startup_ok ..).mpr ⟨(MatchConfig.check_ok ..).mpr rfl, rfl⟩
  exact (MatchRelG2.json_frontend_syntax selection samples started unterminatedFault unterminatedRepeat
    unterminated_repeat_boundary.1 rfl).2

def publicLocation (policy : RegexSourceLanguage.Policy) (pattern : String) :
    Option (Location × RegexSourceLanguage.ErrorCategory) :=
  match ParserSites.parse policy pattern with
  | .error fault => some (locationOf fault.report, MatchCLI.severity fault.report)
  | .ok _ => none

set_option maxRecDepth 4096 in
theorem t04_public_locations :
    let ascii := MatchRelB2.Controls.ascii
    let unicode := MatchRelB2.Controls.unicode
    publicLocation ascii "a{3}" = some (place ⟨1, 4⟩, .unsupported) ∧
      publicLocation unicode "\\é" = some (place ⟨0, 3⟩, .unsupported) ∧
      publicLocation ascii "[z-a]" = some (place ⟨1, 4⟩, .syntax) ∧
      publicLocation unicode "[é" = some (place ⟨0, 3⟩, .syntax) ∧
      publicLocation ascii "a(^b)" = some (place ⟨2, 3⟩, .unsupported) := by
  cbv

end RegexRel.MatchRelG3
