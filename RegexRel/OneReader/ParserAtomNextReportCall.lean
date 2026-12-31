import RegexRel.OneReader.GroupSccNextParserScoped
import RegexRel.OneReader.UnsupportedReport
import RegexRel.OneReader.ValueEquality

namespace RegexRel.OneReader.ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)
open SourceMatch

/-- Match's historical five-field reporting projection and the native
six-field Config are distinct call forms. The caller elects the form
explicitly; a mismatched packet is not filled in or normalized. -/
inductive ConfigForm
  | report
  | native

def ConfigForm.tail (cfg : NativeConfig) : ConfigForm → List Val
  | .report => []
  | .native => [.int cfg.ciExit.toInt]

def ConfigForm.packet (cfg : NativeConfig) : ConfigForm → Val
  | .report => BaseReport.configValue cfg.settings
  | .native => ParserGroup.fullParserConfig cfg

theorem form_nativeCfg (cfg : NativeConfig) (form : ConfigForm) :
    nativeParserCfg cfg (form.tail cfg) = form.packet cfg := by
  cases form with
  | report => exact nativeParserCfg_public cfg
  | native => exact nativeParserCfg_full cfg

/-- Direct parser entry for the checked report interpreter. It validates
the actual call's value-config, executes the checked public parser on the
actual supplied string, and returns its native full Result payload.
Neither a supplied AST nor a supplied diagnostic is accepted as a
callback result. -/
def checkedReportParse (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (arg config : Val) : Option Val := do
  let .str input := arg | none
  guard (ValueEquality.same config (form.packet cfg))
  checkedRankedPublic img budget cfg input (form.tail cfg)

theorem checkedReportParse_config (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (input : String) :
    checkedReportParse img budget cfg form (.str input) (form.packet cfg) =
      checkedRankedPublic img budget cfg input (form.tail cfg) := by
  simp [checkedReportParse,guard]

theorem checkedReportParse_wrongConfig (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (input : String) (config : Val)
    (different : config ≠ form.packet cfg) :
    checkedReportParse img budget cfg form (.str input) config = none := by
  have rejected : ValueEquality.same config (form.packet cfg) = false := by
    cases h : ValueEquality.same config (form.packet cfg)
    · rfl
    · exact False.elim (different ((ValueEquality.same_iff ..).mp h))
  simp [checkedReportParse,guard,rejected]

theorem checkedReportParse_wrongArg (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (arg config : Val)
    (different : ∀ input : String, arg ≠ .str input) :
    checkedReportParse img budget cfg form arg config = none := by
  cases arg <;> simp [checkedReportParse] at *

theorem checkedReportParse_badImage {img : Array String} (bad : parserPublicGate img = false)
    (budget : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm) (input : String) :
    checkedReportParse img budget cfg form (.str input) (form.packet cfg) = none := by
  rw [checkedReportParse_config]
  exact checkedRankedPublic_refused bad budget cfg input _

theorem checkedReportParse_exact {img : Array String} (gate : parserPublicGate img = true)
    (cfg : NativeConfig) (form : ConfigForm) (texts : List String)
    (scope : Scope.Canonical cfg texts) (input : String) (member : input ∈ texts) :
    ∃ budget, checkedReportParse img budget cfg form (.str input) (form.packet cfg) =
      some (publicParserValue (Guarded.parse cfg input)) := by
  obtain ⟨indices,scalars,bytes⟩ := ParserGroup.nativeParserScopeFits cfg texts scope input member
  obtain ⟨budget,ran⟩ := checkedRankedPublic_exact gate cfg input (form.tail cfg) indices scalars bytes
  exact ⟨budget,(checkedReportParse_config img budget cfg form input).trans ran⟩

/-- The native frontend error is the report's actual five-field value.
This theorem deliberately does not pass through MatchRoute.packParse,
whose older two-field error stub is not the captured FrontendError. -/
theorem reportError_full (e : FrontendError) :
    FrontendErrors.encoded e = UnsupportedReport.failureValue e := by
  rcases e with ⟨kind,msg,loc,hint⟩
  cases kind <;> cases hint <;> rfl

theorem checkedReportParse_accepts {img : Array String} (gate : parserPublicGate img = true)
    (cfg : NativeConfig) (form : ConfigForm) (texts : List String)
    (scope : Scope.Canonical cfg texts) (input : String) (member : input ∈ texts)
    (parsed : Parsed) (h : Guarded.parse cfg input = .ok parsed) :
    ∃ budget, checkedReportParse img budget cfg form (.str input) (form.packet cfg) =
      some (.node "Ok" [ParserGroup.modelValue parsed.expr]) := by
  obtain ⟨budget,ran⟩ := checkedReportParse_exact gate cfg form texts scope input member
  rw [h] at ran
  exact ⟨budget,ran⟩

theorem checkedReportParse_rejects {img : Array String} (gate : parserPublicGate img = true)
    (cfg : NativeConfig) (form : ConfigForm) (texts : List String)
    (scope : Scope.Canonical cfg texts) (input : String) (member : input ∈ texts)
    (error : FrontendError) (h : Guarded.parse cfg input = .error error) :
    ∃ budget, checkedReportParse img budget cfg form (.str input) (form.packet cfg) =
      some (.node "Err" [UnsupportedReport.failureValue error]) := by
  obtain ⟨budget,ran⟩ := checkedReportParse_exact gate cfg form texts scope input member
  rw [h] at ran
  change checkedReportParse _ _ _ _ _ _ =
    some (.node "Err" [FrontendErrors.encoded error]) at ran
  rw [reportError_full] at ran
  exact ⟨budget,ran⟩

/-- Override the parser call in a value-memory world. The actual Match
core call passes `[pattern, .ref 70 []]`. Its owner cell is checked,
and no other call is routed to the parser. The caller store is preserved
across the call, since the parser's mutable owner is local. -/
def installReportParser (base : World) (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) : World where
  tagNumber := base.tagNumber
  const := base.const
  call name args s :=
    if name = "parse" then
      match args with
      | [arg,.ref 70 []] => do
        let result ← checkedReportParse img budget cfg form arg (s 70)
        return (result,s)
      | _ => none
    else base.call name args s

theorem installedReportParser_exact {img : Array String} (gate : parserPublicGate img = true)
    (base : World) (cfg : NativeConfig) (form : ConfigForm) (texts : List String)
    (scope : Scope.Canonical cfg texts) (input : String) (member : input ∈ texts) :
    ∃ budget, ∀ s : Store, s 70 = form.packet cfg →
      (installReportParser base img budget cfg form).call "parse" [.str input,.ref 70 []] s =
        some (publicParserValue (Guarded.parse cfg input),s) := by
  obtain ⟨budget,ran⟩ := checkedReportParse_exact gate cfg form texts scope input member
  exact ⟨budget, fun s h => by simp [installReportParser,h,ran]⟩

theorem installedReportParser_wrongOwner (base : World) (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (arg : Val) (s : Store) (root : Nat)
    (different : root ≠ 70) :
    (installReportParser base img budget cfg form).call "parse" [arg,.ref root []] s = none := by
  simp [installReportParser,different]

theorem installedReportParser_other (base : World) (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (name : String) (other : name ≠ "parse")
    (args : List Val) (s : Store) :
    (installReportParser base img budget cfg form).call name args s = base.call name args s := by
  simp [installReportParser,other]

end RegexRel.OneReader.ParserOuter
