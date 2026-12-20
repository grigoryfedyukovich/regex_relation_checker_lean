module

public import RegexRel.SourceMatch.Resource.Builtin
public import RegexRel.SourceMatch.Resource.BuiltinResidual
public import RegexRel.SourceMatch.Resource.BuiltinPayload
public import RegexRel.MatchRelE2LiteralControls
public import RegexRel.SourceMatch.ArgvSelections
import all RegexRel.MatchRelM3Coverage

/-! The dead transition itself still consumes a row and a poll.
Checking only the selected route's attempted prefix is strictly more
precise than checking all scalar positions. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open RustResidualMatch (brzozowski antimirov)
open RustAntimirovSearch (initialForm)
open RustPublicParsedMatch (sourceWord)
open RustResidualAlgebra (Reg)
open MatchRelD1MirCallKeyBudget (routeCharge measure)

open MatchRelM3Coverage (letter testedLetter brz_step brzNext am_step amNext)

private theorem ba_scalars :
    sourceWord "ba" = [testedLetter .ascii false,letter .ascii] := by
  decide +kernel

theorem derivative_dead_suffix_control :
    let start := Reg.fromExpr (MatchRelM3Coverage.literal .ascii)
    (MatchRelE2.attempted brzozowski start (sourceWord "ba")).length = 1 ∧
    memoRows brzozowski sizeOf start (sourceWord "ba") <
      routeCharge brzozowski sizeOf start (sourceWord "ba") := by
  dsimp only
  rw [ba_scalars]
  have dead : brzozowski.dead (brzNext false) = true := by simp [brzozowski, brzNext]
  simp only [memoRows, MatchRelE2.attempted, brz_step, dead, ite_true, List.length_cons,
    List.length_nil, Nat.zero_add, routeCharge, Nat.add_zero, true_and]
  have positive : 0 < sizeOf (brzNext false) := by decide +kernel
  omega

theorem partial_dead_suffix_control :
    let start := RustAntimirovSearch.sourceForm (MatchRelM3Coverage.literal .ascii)
    (MatchRelE2.attempted antimirov start (sourceWord "ba")).length = 1 ∧
    (MatchRelE2.idealKeys antimirov start (sourceWord "ba")).length = 2 := by
  dsimp only
  rw [ba_scalars]
  have empty : antimirov.dead (amNext false) = true := rfl
  simp only [MatchRelE2.idealKeys, MatchRelE2.attempted, am_step, empty, ite_true,
    RustResidualMatch.prefixes, List.length_cons, List.length_nil, Nat.zero_add, and_self]

theorem strict_relocation_control :
    let usable := rowBudget brzozowski sizeOf (Reg.fromExpr (MatchRelM3Coverage.literal .ascii)) "ba" 2
    let one := exactPolicy.one (MatchRelD1MirResidualLayouts.stateStride .brzozowski) usable.states
    0 < one ∧ one < 2 * one := by
  decide +kernel

theorem cap_timeout_control (worker : RustPublicMembership.Implementation) (residual : worker ≠ .nfa) :
    MatchRelE2LiteralControls.checkBA worker 2 0 = some (MatchOrient.emit "ba" .exhausted 2 1 1) ∧
    MatchRelE2LiteralControls.checkBA worker 1 0 = some (MatchOrient.emit "ba" .limit 1 1 1) ∧
    MatchRelE2LiteralControls.checkBA worker 1 1 = some (MatchOrient.emit "ba" .timeout 1 0 1) :=
  MatchRelE2LiteralControls.three_outcomes worker residual

open MatchRelM3Coverage (pattern)
open Builtin.Examples (config)
open Public.Cases (time)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open RegexConfig (Selection)
open MatchOrient (worker mode)

private theorem profile_bounds (selection : Selection) (tree : Parsed) (subject : String) :
    let p := decisionProfile selection tree subject
    p.need ≤ subject.length + 1 ∧ p.attempts ≤ subject.length := by
  let oriented := mode selection.orientation
  let e := MatchOrient.orient oriented (eraseAnchors tree.expr)
  let word := sourceWord (MatchOrient.send oriented subject)
  have len : word.length = subject.length := MatchOrient.send_length ..
  unfold decisionProfile
  cases worker selection.backend with
  | nfa => exact ⟨le_rfl,le_rfl⟩
  | derivative =>
    let key := Reg.fromExpr e
    change (MatchRelE3.residualProfile brzozowski key word).need ≤ subject.length+1 ∧
      (MatchRelE2.attempted brzozowski key word).length ≤ subject.length
    rw [← len]
    exact ⟨MatchRelG1Resources.residual_profile_scalar_bound _ _ _,
      (MatchRelE2.attempted_bound _ _ _).1⟩
  | antimirov =>
    let key := RustAntimirovSearch.sourceForm e
    change (MatchRelE3.residualProfile antimirov key word).need ≤ subject.length+1 ∧
      (MatchRelE2.attempted antimirov key word).length ≤ subject.length
    rw [← len]
    exact ⟨MatchRelG1Resources.residual_profile_scalar_bound _ _ _,
      (MatchRelE2.attempted_bound _ _ _).1⟩

theorem literal_reserves (s : Selection) (a : Alphabet) :
    Reserve (config a) (time 1) s (pattern a) (pattern a) := by
  intro tree _
  obtain ⟨cap,attempts⟩ := profile_bounds s tree (pattern a)
  have len : (pattern a).length = 1 := by cases a <;> decide
  refine ⟨cap.trans (by simpa only [len] using (show 2 ≤ (config a).cap.toNat from le_rfl)),?_⟩
  apply (MatchRelE3.timely_iff_deadline (by cases a <;> decide) _).mp
  intro i hi
  change MatchSource.clock (time 1).worker i < 1
  exact (Public.Cases.timely 1 i).mpr (hi.trans_le (attempts.trans (le_of_eq len)))

open MatchRelG3RawNfa.Controls (files formatter)
open Argv.Syntax (sample exampleInput fixture sample_ordinary fixture_agrees)

theorem literal_publications {f : ProcessPin.Files} {p} (pin : ProcessPin.load f = some p)
    (s : Selection) (a : Alphabet) (json : Bool) :
    let svc := fixture (fun _ => false)
    let args := sample s a json
    let input := exampleInput s a json
    ∃ ans, Publish.process f 2 1 (time 1) 42000000 svc args files formatter =
      some (Publish.output input (config a) ByteArray.empty ans) ∧
      (MatchCLI.status ans = .yes ∨ MatchCLI.status ans = .no) := by
  dsimp only
  have ordinary := sample_ordinary s a json (fixture (fun _ => false)) rfl (fixture_agrees _ _)
  have start : Config.startup (exampleInput s a json) files formatter =
      .ok (config a,ByteArray.empty) := Builtin.Examples.starts s a
  obtain ⟨_,r,published,definite,_⟩ := builtin_match_publication_reserve_sound
    (ns := 42000000) (states := 2) (edges := 1) (t := time 1) pin ordinary start
    (Builtin.Examples.domain a) (Builtin.Examples.admissible a)
    (by unfold MatchRelG3MeterWidths.DurationReading; decide) (literal_reserves s a)
  exact ⟨_,published.delivered,definite⟩

end RegexRel.SourceMatch.Resource
