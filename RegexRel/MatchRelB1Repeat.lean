module

public import RegexRel.RegexConfig
public import RegexRel.RustParserRepeat
public import RegexRel.RustNfaCompile

@[expose] public section
namespace RegexRel.MatchRelB1

open RegexConfig (Config sourceProfile)
open RustAstAdapter (Expr)
open RustParserRepeat (Bounds parseBraces repeated braced_bounds)
open RustNfaCompile (SourceAdmissible)

/-- The parser applies the effective repeat limit to explicit counts. The
    builder uses the resulting counts and separately checks the machine bound. -/
theorem repeat_policy_plan (config : Config) (wordMax : Nat) (text : String)
    (cursor : Nat) (body : Expr) (bounds : Bounds)
    (width : config.maxRepeat ≤ wordMax)
    (parsed : parseBraces (sourceProfile wordMax config) text cursor = .ok bounds) :
    bounds.hi.getD bounds.lo ≤ config.maxRepeat ∧
      (SourceAdmissible wordMax (repeated text body bounds) ↔ SourceAdmissible wordMax body) := by
  obtain ⟨ordered, configured, explicit⟩ :=
    braced_bounds (sourceProfile wordMax config) text cursor bounds parsed
  have fits : bounds.hi.getD bounds.lo ≤ config.maxRepeat := configured explicit
  refine ⟨fits, ?_⟩
  cases upper : bounds.hi with
  | none =>
    have lowerFits : bounds.lo ≤ wordMax := by simpa [upper] using fits.trans width
    simp [SourceAdmissible, repeated, RustNfaCompile.plan, upper, lowerFits]
  | some ceiling =>
    have upperFits : ceiling ≤ wordMax := by simpa [upper] using fits.trans width
    simp [SourceAdmissible, repeated, RustNfaCompile.plan, upper, ordered ceiling upper, upperFits]

end RegexRel.MatchRelB1
