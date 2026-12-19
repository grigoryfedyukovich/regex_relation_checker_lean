module

public import RegexRel.MatchRelA4StepCaptured
public import RegexRel.MatchRelA1MirRefine

@[expose] public section
namespace RegexRel.MatchRelA4StepRefine

open RustNfaArena RustNfaStep RustNfaClosure MatchRelA4 MatchRelA4StepDecode
open MatchRelA4StepCaptured (captured skipMarkWrite testMissInstead allInitiallySeen pushSeenInstead)

abbrev lookup := MatchRelA1MirCaptured.captured.lower

theorem translated_evalRow (capacity : Nat) (c : Scalar) (es : List Transition) :
    evalRow lookup capacity c es = collectRow capacity c es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    funext work
    rw [evalRow, (MatchRelA1MirRefine.translated_lookup_refines e.label c).1, collectRow]
    simp only [Except.toOption, Option.bind_eq_bind, Option.bind_some, ih, labelMatches]
    rfl

theorem translated_evalRows (g : Nfa) (capacity : Nat) (c : Scalar) (ids : List Nat) :
    evalRows lookup g capacity c ids = collectRows g capacity c ids := by
  induction ids with
  | nil => rfl
  | cons id ids ih =>
    funext work
    rw [evalRows, collectRows]
    simp only [translated_evalRow, ih]

theorem translated_targets (g : Nfa) (capacity : Nat) (c : Scalar) (ids : List Nat) :
    captured.targets lookup g capacity ids c = targets g capacity c ids := by
  unfold Plan.targets targets
  rw [show captured = standard from rfl, standard_subset, translated_evalRows]
  rfl

/-- Covers the captured move body with the generated lookup running on each
    transition. `close` remains a separately supplied project callee. -/
theorem translated_step_open (close : ClosureCall) (g : Nfa) (capacity : Nat) (ids : List Nat) (c : Scalar) :
    captured.run lookup close g capacity ids c = (targets g capacity c ids).bind (close g capacity) := by
  rw [Plan.run, translated_targets]

theorem translated_step (g : Nfa) (capacity : Nat) (ids : List Nat) (c : Scalar) :
    captured.run lookup RustNfaSubset.closureSubset g capacity ids c = step g capacity ids c :=
  translated_step_open RustNfaSubset.closureSubset g capacity ids c

theorem translated_step_semantics {r g capacity} (wf : NfaWF r g)
    (room : g.states.length ≤ capacity) (ids : List Nat)
    (ok : RustNfaSubset.Canonical g.states.length ids) (c : Scalar) :
    ∃ next, captured.run lookup RustNfaSubset.closureSubset g capacity ids c = some next ∧
      RustNfaSubset.Canonical g.states.length next ∧
      represented g next = (interpret g wf).toMathlib.stepSet (represented g ids) c := by
  rw [translated_step]
  exact step_semantic wf capacity room ids c ok

open RustNfaStep.Controls (graph snow ascii)

/-- A duplicated edge discriminates the mark write at the seed-vector boundary.
    The compiler's other mutated branch/literal choices change the final subset. -/
theorem step_mutations :
    captured.targets lookup graph 3 [0] snow = some [1] ∧
    skipMarkWrite.targets lookup graph 3 [0] snow = some [1, 1] ∧
    captured.run lookup RustNfaSubset.closureSubset graph 3 [0] snow = some [1, 2] ∧
    captured.run lookup RustNfaSubset.closureSubset graph 3 [0] ascii = some [] ∧
    allInitiallySeen.run lookup RustNfaSubset.closureSubset graph 3 [0] snow = some [] ∧
    testMissInstead.run lookup RustNfaSubset.closureSubset graph 3 [0] snow = some [] ∧
    pushSeenInstead.run lookup RustNfaSubset.closureSubset graph 3 [0] snow = some [] := by
  decide +kernel


end RegexRel.MatchRelA4StepRefine
