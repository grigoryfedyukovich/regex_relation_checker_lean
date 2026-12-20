module

public import RegexRel.SourceMatch.BuiltinQualified
public import RegexRel.SourceMatch.PublicControls

/-! Nonvacuity for the entire selection space, including the two different
byte widths of the literal fixtures. The supplied Rust pin is checked
separately by the generated positive admission certificate. -/

@[expose] public section
namespace RegexRel.SourceMatch.Builtin.Examples

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3RawNfa.Controls (files formatter)
open MatchRelG3CliEndpoint (Input)
open MatchRelM3Coverage (resources pattern)
open MatchRelB4TypedLiteral (tree)
open Public.Cases (time)
open RegexConfig (Selection)

def config (a : Alphabet) : NativeConfig := {alphabet := a,cap := 2,deadline := 1}

def input (s : Selection) (a : Alphabet) : Input :=
  let old := MatchRelG3RawNfa.Controls.input (config a)
  ⟨{old.options with backend := some s.backend, inner := some s.inner, orientation := some s.orientation},pattern a,pattern a,
    by cases a <;> decide, by cases a <;> decide⟩

theorem starts (s : Selection) (a : Alphabet) :
    Config.startup (input s a) files formatter = .ok (config a,ByteArray.empty) := by
  cases a <;> rfl

theorem parsed (a : Alphabet) :
    ParserSites.parse (config a).policy (pattern a) = .ok (tree a) := by
  have good : RegexConfig.ValidConfig ⟨a, 2, 1, 1000, false, 10⟩ := by
    simp [RegexConfig.ValidConfig]
  exact MatchRelB4TypedLiteral.parse_exact a 2 1 1000 false 10 .never true good

theorem admissible (a : Alphabet) :
    RegexSourceLanguage.TextAdmission (config a).policy (pattern a).toList :=
  (Parse.admitted ..).mpr ⟨_,(Parse.run_ok ..).mpr (parsed a)⟩

theorem domain (a : Alphabet) : Public.Domain resources (time 1) (config a) (pattern a) (pattern a) := by
  refine ⟨rfl,(Parse.ready_iff _).mpr (by cases a <;> decide),by cases a <;> decide,
    by cases a <;> decide,Public.Cases.valid _ _ (by cases a <;> decide),?_⟩
  intro t h
  rw [parsed] at h
  cases Except.ok.inj h
  cases a <;> refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩⟩ <;>
    (try unfold MatchRelC1NfaResource.FitsLayout) <;> decide +kernel

theorem all_decide {f : BuiltinPin.Files} {p} (pin : BuiltinPin.load f = some p)
    (s : Selection) (a : Alphabet) :
    (input s a).options.selection = s ∧ (config a).alphabet = a ∧
    Ready 2 1 (time 1) (input s a) files formatter ∧
    ∃ y : MatchReport.Record, configured f 2 1 (time 1) (input s a) files formatter =
      .ok (ByteArray.empty,some (.ok (.inl y),[.graph,.expression])) ∧ Definite y := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro cfg header h
    rw [starts] at h
    cases Except.ok.inj h
    exact domain a
  · have bound : (input s a).subject.length = 1 := by change (pattern a).length = 1; cases a <;> decide
    have cap : (input s a).subject.length + 1 ≤ (config a).cap.toNat := by rw [bound]; exact le_rfl
    have early : ∀ i < (input s a).subject.length, MatchSource.clock (time 1).worker i <
        (config a).deadline.toNat := by
      rw [bound]
      exact fun i hi => (Public.Cases.timely _ _).mpr hi
    obtain ⟨y,out,d,_⟩ := builtin_analysis_sufficient (states := 2) (edges := 1) (t := time 1)
      pin (starts s a) (domain a) (admissible a) cap early
    exact ⟨y,out,d⟩

end RegexRel.SourceMatch.Builtin.Examples
