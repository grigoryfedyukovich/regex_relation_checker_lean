import RegexRel.OneReader.RankedFrontend
import RegexRel.OneReader.BuilderRecResource
import RegexRel.OneReader.GroupSccNextParserScoped
namespace RegexRel.OneReader.RankedFrontend
open ParserOuter FrontendValueAdapter
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open RustNfaArena RustNfaCompile
open RustParserStream
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
set_option maxHeartbeats 3000000

/-- Existing canonical scope discharges parser machine bounds. The reserve
space requirement is needed ONLY on the successful size-check branch;
both parser and size refusal are actually executed without an allocation
or admitted builder premise. The graph uses the exact old reserve. -/
theorem scoped_exact {img : Array String} (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (buildGate : repeatGate img = true) (cfg : NativeConfig) (input : String)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts) (member : input ∈ texts)
    (space : ∀ t n, SourceMatch.Guarded.parse cfg input = .ok t →
      required t.expr cfg.cap.toNat = .ok n → ArenaPlan.space (ArenaPlan.reserve t) t = true) :
    ∃ pb sizeFuel B R depth entryFuel,
      run img pb cfg input [] sizeFuel B R depth entryFuel = model ArenaPlan.reserve cfg input := by
  obtain ⟨len,scalarFits,bytes⟩ := ParserGroup.nativeParserScopeFits cfg texts scope input member
  obtain ⟨pb,parsed⟩ := checkedRankedPublic_scoped parserGate cfg texts scope input member
  cases parse : SourceMatch.Guarded.parse cfg input with
  | error e =>
    exact ⟨pb,0,0,0,0,0,by simp [run,model,parsed,parse,publicParserValue,errVal]⟩
  | ok t =>
    cases sized : required t.expr cfg.cap.toNat with
    | error why =>
      let fuel := 2*sizeOf t.expr+1
      have width : cfg.cap.toNat < SizeRec.word := cfg.cap.toNat_lt
      have checked := SizeRec.checkedRequired_exact img t.expr cfg.cap.toNat fuel sizeGate width (by rfl)
      refine ⟨pb,fuel+1,0,0,0,0,?_⟩
      simp only [run,parsed,parse,publicParserValue,okVal,bind,pure,Option.bind_some,model,sized]
      rw [runValue_eq]
      simp [SizedBuilderEntry.run,checked,sized]
    | ok n =>
      have ⟨fit,envelope⟩ := reserve_fit (space t n parse sized)
      have admitted := guarded_admitted parse
      apply exact parserGate sizeGate entryGate buildGate cfg input [] len scalarFits bytes ArenaPlan.reserve
      intro other eq
      have same := Except.ok.inj (parse.symm.trans eq)
      subst other
      exact ⟨fit,fun _ _ => ⟨admitted,envelope⟩⟩

/-- For a small-cap release scope, the old proven size
bound itself implies arena space. No separate fit premise is needed. -/
theorem small_cap_exact {img : Array String} (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (buildGate : repeatGate img = true) (cfg : NativeConfig) (input : String)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts) (member : input ∈ texts)
    (small : cfg.cap.toNat ≤ 2^20) :
    ∃ pb sizeFuel B R depth entryFuel,
      run img pb cfg input [] sizeFuel B R depth entryFuel = model ArenaPlan.reserve cfg input :=
  scoped_exact parserGate sizeGate entryGate buildGate cfg input texts scope member
    (fun _ _ _ sized => reserve_small sized small)

/-- The existing canonical scope itself enforces the small cap, so
no additional resource proof hypothesis remains for the frontend theorem.
All selected witnesses are numeric evaluator fuel and schedules. -/
theorem canonical_exact {img : Array String} (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (buildGate : repeatGate img = true) (cfg : NativeConfig) (input : String)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts) (member : input ∈ texts) :
    ∃ pb sizeFuel B R depth entryFuel,
      run img pb cfg input [] sizeFuel B R depth entryFuel = model ArenaPlan.reserve cfg input :=
  small_cap_exact parserGate sizeGate entryGate buildGate cfg input texts scope member scope.cap.2

end RegexRel.OneReader.RankedFrontend
