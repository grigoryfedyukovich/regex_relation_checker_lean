module

public import RegexRel.MatchRelA4ValidateCaptured

@[expose] public section
namespace RegexRel.MatchRelA4ValidateRefine

open MatchRelA4ValidateDecode
open MatchReportValidation (Verdict Witness claim)
open MatchRelA4ValidateCaptured
open RustNfaArena (Nfa)

def mismatch (svc : Services) (input : String) (claimed actual : Bool) : Error :=
  .internal ("match(" ++ svc.debugInput input ++ ") reported " ++ toString claimed ++
    " but independent NFA replay says " ++ toString actual)

/-- Closed dispatch and comparison equations with the independent replay and
    timing calls supplied separately. -/
theorem captured_refines (replay : Matches) (svc : Services) (r : Report Payload) (g : Nfa) (input : String) :
    captured.run replay svc r g input =
    match claim r.verdict with
    | none => some (r, .ok ())
    | some claimed => svc.now.bind fun started => (replay g input).bind fun actual =>
      if actual = claimed then captured.finish svc r started
      else some (r, .error (mismatch svc input claimed actual)) := by
  cases verdict : r.verdict <;>
    simp [Plan.run, verdict, claim, Plan.shouldValidate, captured, verdictTag,
      Plan.claimed, Plan.isError, mismatch, Template.message, Option.bind_eq_bind]
  all_goals
    cases svc.now <;> cases replay g input <;> try rfl
    rename_i observed
    cases observed <;> rfl

theorem captured_nondetermining (replay : Matches) (svc : Services) (r : Report Payload) (g : Nfa)
    (input : String) (status : claim r.verdict = none) :
    captured.run replay svc r g input = some (r, .ok ()) := by
  rw [captured_refines, status]

theorem captured_mismatch (replay : Matches) (svc : Services) (r : Report Payload) (g : Nfa)
    (input : String) (started : Nat) (claimed actual : Bool) (status : claim r.verdict = some claimed)
    (time : svc.now = some started) (observed : replay g input = some actual) (different : actual ≠ claimed) :
    captured.run replay svc r g input = some (r, .error (mismatch svc input claimed actual)) := by
  rw [captured_refines, status, time, observed]
  simp [different]

theorem captured_success (replay : Matches) (svc : Services) (r : Report Payload) (g : Nfa)
    (input : String) (started elapsed total : Nat) (b : Bool) (status : claim r.verdict = some b)
    (time : svc.now = some started) (observed : replay g input = some b)
    (sampled : svc.elapsedMillis started = some elapsed) (fits : elapsed < 2^128)
    (refreshed : svc.refreshTotal { r.timings.phases with validate := elapsed }
      r.timings.renderingMs r.timings.totalMs = some total) :
    captured.run replay svc r g input = some (r.finishUpdate "in_language" elapsed total, .ok ()) := by
  rw [captured_refines, status, time, observed]
  simp only [Option.bind_some, ↓reduceIte]
  exact finish_success captured svc r started elapsed total sampled fits refreshed

theorem captured_success_fields (r : Report Payload) (elapsed total : Nat) :
    let updated := r.finishUpdate "in_language" elapsed total
    updated.payload = r.payload ∧ updated.verdict = r.verdict ∧
    updated.witness.map Witness.value = r.witness.map Witness.value ∧
    updated.witness.map Witness.codepoints = r.witness.map Witness.codepoints ∧
    updated.witness.map Witness.relation = r.witness.map (fun _ => "in_language") ∧
    updated.timings.phases.parse = r.timings.phases.parse ∧
    updated.timings.phases.build = r.timings.phases.build ∧
    updated.timings.phases.backend = r.timings.phases.backend ∧
    updated.timings.phases.extract = r.timings.phases.extract ∧
    updated.timings.renderingMs = r.timings.renderingMs ∧
    updated.timings.phases.validate = elapsed ∧ updated.timings.totalMs = total := by
  have h := relabel_keeps_witness "in_language" r.witness
  exact ⟨rfl, rfl, h.1, h.2.1, h.2.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace Controls

abbrev graph := RustNfaStep.Controls.graph

def fixture : Report Nat :=
  ⟨.yes, some ⟨"witness value", "before", 13⟩, ⟨⟨1, 2, 3, 4, 88⟩, 6, 99⟩, 44⟩

def services : Services :=
  ⟨some 17, fun token => if token = 17 then some 5 else none,
    fun str => "\"" ++ str ++ "\"", fun phases rendering _ => some (MatchJSON.sum phases rendering)⟩

def onlyOriginal : Matches := fun g s => some (g.start == 0 && s == "雪")

def noClock : Services := { services with now := none, elapsedMillis := fun _ => none }

def noFinish : Services := { services with elapsedMillis := fun _ => none }

theorem validator_mutations :
    captured.run onlyOriginal services fixture graph "雪" = some (fixture.finishUpdate "in_language" 5 21, .ok ()) ∧
    skipListed.run onlyOriginal services fixture graph "雪" = some (fixture, .ok ()) ∧
    invertError.run onlyOriginal services fixture graph "雪" =
      some (fixture, .error (.internal "match(\"雪\") reported true but independent NFA replay says true")) ∧
    compareNo.run onlyOriginal services fixture graph "雪" =
      some (fixture, .error (.internal "match(\"雪\") reported false but independent NFA replay says true")) ∧
    leftRelation.run onlyOriginal services fixture graph "雪" = some (fixture.finishUpdate "left_only" 5 21, .ok ()) ∧
    formatChanged.run onlyOriginal services fixture graph "wrong" =
      some (fixture, .error (.internal "Match(\"wrong\") reported true but independent NFA replay says false")) := by
  repeat' first | apply And.intro | rfl

theorem validator_operand_controls :
    captured.run onlyOriginal noFinish fixture graph "witness value" =
      some (fixture, .error (.internal "match(\"witness value\") reported true but independent NFA replay says false")) ∧
    captured.run onlyOriginal noFinish fixture { graph with start := 1 } "雪" =
      some (fixture, .error (.internal "match(\"雪\") reported true but independent NFA replay says false")) ∧
    captured.run (fun _ _ => none) noClock { fixture with verdict := .unknown } graph "雪" =
      some ({ fixture with verdict := .unknown }, .ok ()) ∧
    captured.run (fun _ _ => none) services fixture graph "雪" = none ∧
    captured.run onlyOriginal services { fixture with witness := none } graph "雪" =
      some (({ fixture with witness := none } : Report Nat).finishUpdate "in_language" 5 21, .ok ()) := by
  repeat' first | apply And.intro | rfl

end Controls


end RegexRel.MatchRelA4ValidateRefine
