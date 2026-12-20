module
public import RegexRel.SourceMatch.PublishInput

/-! Every publication selection has a concrete command and a compatible
supply reaching a definite answer on the same checked source files. -/

@[expose] public section
namespace RegexRel.SourceMatch.Publish
open MatchRelG3RawNfa.Controls (files formatter)
open MatchRelM3Coverage (pattern)
open Public.Cases (time)
open Argv.Syntax (sample exampleInput fixture sample_ordinary fixture_agrees)
open Builtin.Examples (config domain admissible)
open RegexConfig (Selection)

theorem all_publish {f : ProcessPin.Files} {p} (pin : ProcessPin.load f = some p)
    (s : Selection) (a : Alphabet) (json : Bool) :
    let svc := fixture (fun _ => false)
    let args := sample s a json
    let input := exampleInput s a json
    Argv.decode svc args = some input ∧ input.options.selection = s ∧
    input.options.json = json ∧ (config a).alphabet = a ∧
    Config.startup input files formatter = .ok (config a,ByteArray.empty) ∧
    ∃ ans, process f 2 1 (time 1) 42000000 svc args files formatter =
      some (output input (config a) ByteArray.empty ans) ∧
      (MatchCLI.status ans = .yes ∨ MatchCLI.status ans = .no) := by
  have ordinary := sample_ordinary s a json (fixture (fun _ => false)) rfl (fixture_agrees _ _)
  have start : Config.startup (exampleInput s a json) files formatter =
      .ok (config a,ByteArray.empty) := Builtin.Examples.starts s a
  have len : (exampleInput s a json).subject.length = 1 := by
    change (pattern a).length = 1
    cases a <;> decide
  have cap : (exampleInput s a json).subject.length + 1 ≤ (config a).cap.toNat := by
    rw [len]; exact le_rfl
  have early : ∀ i < (exampleInput s a json).subject.length, MatchSource.clock (time 1).worker i <
      (config a).deadline.toNat := by
    rw [len]; exact fun i hi => (Public.Cases.timely _ _).mpr hi
  obtain ⟨ans,got,definite,_⟩ := match_source_decides
    (ns := 42000000) (states := 2) (edges := 1) (t := time 1) pin ordinary start
    (domain a) (admissible a) (by unfold MatchRelG3MeterWidths.DurationReading; decide) cap early
  exact ⟨Argv.decode_exact ordinary,rfl,rfl,rfl,start,ans,got,definite⟩

end RegexRel.SourceMatch.Publish
