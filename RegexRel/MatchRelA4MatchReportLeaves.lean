module

public import RegexRel.MatchRelA4MatchReportRefine
public import RegexRel.MatchRelA4ReportLeaves

@[expose] public section
namespace RegexRel.MatchRelA4MatchReport

open MatchRelA4ReportLeaves (runWitness pinnedWitness standardWitnessCalls witness_new_exact
  witnessNew refreshTotal refresh_total_exact)
open RustNfaArena (Nfa)
open MatchJSON (Settings)
open MatchReport (Evidence RawResult Record)

/-- Execute the checked witness closure body only for the branch that
constructs it and only when the worker returned a witness string. -/
def executeWitness (image : Image) (r : RawResult) : Option (Option Evidence) :=
  if (image.branch r.code).useWitness then
    match r.witness with
    | none => some none
    | some value => (runWitness pinnedWitness standardWitnessCalls value image.relation).map some
  else some none

theorem executeWitness_matches_arguments {Backend : Type} (image : Image) (g : Nfa)
    (r : RawResult) (cfg : Settings) (parse build : Nat) (backend : Backend) :
    executeWitness image r = some (arguments image modelCalls g r cfg parse build backend).witness := by
  unfold executeWitness arguments
  dsimp only [modelCalls]
  split
  · cases r.witness <;>
      simp [witness_new_exact,witnessNew,modelWitness,String.length_toList]
  · rfl

/-- Execute the captured witness and total-refresh bodies at their call
sites. The remaining base constructor fields use the explicit model. -/
def executeWithLeaves {Backend : Type} (image : Image) (g : Nfa) (input : String)
    (r : RawResult) (cfg : Settings) (parse build : Nat) (backend : Backend) : Option Record := do
  let witness ← executeWitness image r
  let a := arguments image modelCalls g r cfg parse build backend
  let base := modelBase {a with witness}
  let total ← refreshTotal base.phases 0 0
  let report := {base with total}
  return if report.verdict = image.attachOn then {report with input := some input} else report

theorem executeWithLeaves_exact {Backend : Type} (image : Image) (g : Nfa) (input : String)
    (r : RawResult) (cfg : Settings) (parse build : Nat) (backend : Backend) :
    executeWithLeaves image g input r cfg parse build backend =
      executeModel image g input r cfg parse build backend := by
  let a := arguments image modelCalls g r cfg parse build backend
  let base := modelBase a
  have sameArgument : {a with witness := a.witness} = a := by cases a; rfl
  have totalFormula : MatchJSON.sum base.phases 0 = base.total := rfl
  unfold executeWithLeaves executeModel executeProject execute
  rw [executeWitness_matches_arguments image g r cfg parse build backend]
  simp only [Option.bind_eq_bind,Option.bind_some]
  change (do
    let total ← refreshTotal (modelBase {a with witness := a.witness}).phases 0 0
    let report := {modelBase {a with witness := a.witness} with total}
    return if report.verdict = image.attachOn then {report with input := some input} else report) =
      if (if base.verdict = image.attachOn then {base with input := some input} else base).total < 2^128
      then some (if base.verdict = image.attachOn then {base with input := some input} else base)
      else none
  rw [sameArgument,refresh_total_exact]
  rw [show MatchJSON.sum (modelBase a).phases 0 = base.total from totalFormula]
  change (if base.total < 2^128 then some base.total else none).bind
    (fun total =>
      let report := {base with total}
      some (if report.verdict = image.attachOn then {report with input := some input} else report)) = _
  by_cases attach : base.verdict = image.attachOn
  · rw [ite_eq_left attach]
    by_cases fits : base.total < 2^128
    · simp only [fits,ite_true,Option.bind_some,attach]
    · simp only [fits,ite_false,Option.bind_none]
  · rw [ite_eq_right attach]
    by_cases fits : base.total < 2^128
    · simp only [fits,ite_true,Option.bind_some,attach,ite_false]
    · simp only [fits,ite_false,Option.bind_none]

/-- Compose the translated outcome dispatcher, witness constructor and
total-refresh artifacts before witness validation. -/
theorem captured_report_with_leaves_refines {Backend : Type} (g : Nfa) (input : String)
    (r : RawResult) (cfg : Settings) (parse build : Nat) (backend : Backend) :
    executeWithLeaves capturedReport g input r cfg parse build backend =
      if parse + build + r.analysis + r.extraction < 2^128 then
        some (MatchReport.fromOutcome ⟨cfg,g.states.length,parse,build⟩ input r) else none :=
  (executeWithLeaves_exact capturedReport g input r cfg parse build backend).trans
    (captured_report_width g input r cfg parse build backend)

end RegexRel.MatchRelA4MatchReport
