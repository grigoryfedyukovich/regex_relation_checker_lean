module

public import RegexRel.RustSourceLoop
public import RegexRel.AlgorithmAgreement

@[expose] public section

/-!
# Source-level CEGAR agreement with finite relation algorithms

The complete runner uses the source-tree refinement loop, bounded scalar
abstract probes, and a total finite Antimirov fallback on the original source
trees. Its verdict agrees with the independent Antimirov and Thompson relation
decisions. This does not identify source abstraction with binary-core subtree
abstraction: only the concrete fallback lowers the unabstracted source trees.

Complete mode grants every abstract budget request and cannot return unknown.
Its negative fallback proves a verdict without extracting a witness. Bounded
runs instead agree when both answers are definitive; they may stop differently
and return different witnesses. These claims concern the displayed Lean source
algorithms, not arbitrary Rust backend traces, wall-clock timing, or Debug text.
-/

namespace RegexRel.RustSourceAgreement

open RustAstAdapter CegarLoop RustSourceLoop

variable {n : Nat}

/-- Always-available bounded abstract probes followed, when needed, by the
total finite relation decision on the original source expressions. -/
def runComplete (relation : Relation) (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (allowMarkers : Bool) (maxRefinements : Nat) (abstractBounds : Bounds) :
    Outcome Scalar n :=
  RustSourceLoop.run relation le left right target code allowMarkers maxRefinements
    (fun _ => some abstractBounds)
    (fun _ => some (CegarAgreement.totalAnswer relation Atom.test (core left) (core right)))

theorem runComplete_sound (relation : Relation) (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (hinj : Function.Injective code) (allowMarkers : Bool)
    (maxRefinements : Nat) (abstractBounds : Bounds) :
    (runComplete relation le left right target code allowMarkers maxRefinements
      abstractBounds).report.answer.Sound relation left.denote right.denote := by
  apply RustSourceLoop.run_sound relation le left right target code hinj
    allowMarkers maxRefinements (fun _ => some abstractBounds)
    (fun _ => some (CegarAgreement.totalAnswer relation Atom.test (core left) (core right)))
  intro index answer h
  have heq : CegarAgreement.totalAnswer relation Atom.test (core left) (core right) =
      answer := Option.some.inj h
  rw [← heq]
  simpa only [core_denote] using
    CegarAgreement.totalAnswer_sound relation Atom.test (core left) (core right)

/-- Even inconclusive abstract searches terminate in the definitive finite
fallback once refinement fuel or active entries are exhausted. -/
theorem runComplete_definitive (relation : Relation) (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (allowMarkers : Bool) (maxRefinements : Nat) (abstractBounds : Bounds) :
    (runComplete relation le left right target code allowMarkers maxRefinements
      abstractBounds).report.answer.verdict ≠ .unknown := by
  apply RustSourceLoop.run_definitive relation le left right target code
    allowMarkers maxRefinements (fun _ => some abstractBounds)
    (fun _ => some (CegarAgreement.totalAnswer relation Atom.test (core left) (core right)))
  · intro index
    exact ⟨abstractBounds, rfl⟩
  · intro index
    exact CegarAgreement.totalAnswer_definitive relation Atom.test (core left) (core right)

theorem runComplete_verdict (relation : Relation) (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (hinj : Function.Injective code) (allowMarkers : Bool)
    (maxRefinements : Nat) (abstractBounds : Bounds) :
    (runComplete relation le left right target code allowMarkers maxRefinements
      abstractBounds).report.answer.verdict =
      (CegarAgreement.totalAnswer relation Atom.test (core left) (core right)).verdict := by
  have htotal : (CegarAgreement.totalAnswer relation Atom.test (core left) (core right)).Sound
      relation left.denote right.denote := by
    simpa only [core_denote] using
      CegarAgreement.totalAnswer_sound relation Atom.test (core left) (core right)
  exact Policies.definitive_agreement
    (Answer.sound_verdict relation _ _ _
      (runComplete_sound relation le left right target code hinj allowMarkers
        maxRefinements abstractBounds))
    (Answer.sound_verdict relation _ _ _ htotal)
    (runComplete_definitive relation le left right target code allowMarkers
      maxRefinements abstractBounds)
    (CegarAgreement.totalAnswer_definitive relation Atom.test (core left) (core right))

def completeDecision (relation : Relation) (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (allowMarkers : Bool) (maxRefinements : Nat) (abstractBounds : Bounds) : Bool :=
  decide ((runComplete relation le left right target code allowMarkers maxRefinements
    abstractBounds).report.answer.verdict = .yes)

theorem completeDecision_eq_decideRelation (relation : Relation) (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (hinj : Function.Injective code) (allowMarkers : Bool)
    (maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision relation le left right target code allowMarkers maxRefinements
      abstractBounds = CegarAgreement.decideRelation relation Atom.test (core left) (core right) := by
  unfold completeDecision
  rw [runComplete_verdict relation le left right target code hinj allowMarkers
    maxRefinements abstractBounds]
  cases h : CegarAgreement.decideRelation relation Atom.test (core left) (core right) <;>
    simp [CegarAgreement.totalAnswer, h, Answer.verdict]

theorem completeDecision_correct (relation : Relation) (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (hinj : Function.Injective code) (allowMarkers : Bool)
    (maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision relation le left right target code allowMarkers maxRefinements
      abstractBounds = true ↔ Holds relation left.denote right.denote := by
  rw [completeDecision_eq_decideRelation relation le left right target code hinj
    allowMarkers maxRefinements abstractBounds, CegarAgreement.decideRelation_correct,
    core_denote, core_denote]

/-- Source CEGAR and the finite Antimirov equivalence decision return the same
Boolean for every source pair and every injective marker allocation. -/
theorem cegar_equivalent_eq_partial (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (hinj : Function.Injective code) (allowMarkers : Bool)
    (maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision .equivalent le left right target code allowMarkers maxRefinements
      abstractBounds = RegexDecision.equivalent Atom.test (core left) (core right) :=
  completeDecision_eq_decideRelation .equivalent le left right target code hinj
    allowMarkers maxRefinements abstractBounds

theorem cegar_included_eq_partial (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (hinj : Function.Injective code) (allowMarkers : Bool)
    (maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision .included le left right target code allowMarkers maxRefinements
      abstractBounds = RegexDecision.included Atom.test (core left) (core right) :=
  completeDecision_eq_decideRelation .included le left right target code hinj
    allowMarkers maxRefinements abstractBounds

theorem cegar_equivalent_eq_thompson (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (hinj : Function.Injective code) (allowMarkers : Bool)
    (maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision .equivalent le left right target code allowMarkers maxRefinements
      abstractBounds = Search.decideEquivalent (thompsonMachine Atom.test (core left))
        (thompsonMachine Atom.test (core right)) := by
  rw [cegar_equivalent_eq_partial le left right target code hinj allowMarkers
    maxRefinements abstractBounds, thompson_equivalent_eq_partial]

theorem cegar_included_eq_thompson (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (hinj : Function.Injective code) (allowMarkers : Bool)
    (maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision .included le left right target code allowMarkers maxRefinements
      abstractBounds = Search.decideIncluded (thompsonMachine Atom.test (core left))
        (thompsonMachine Atom.test (core right)) := by
  rw [cegar_included_eq_partial le left right target code hinj allowMarkers
    maxRefinements abstractBounds, thompson_included_eq_partial]

/-- The complete source result also characterizes the independent Brzozowski
matchers on every finite scalar word, without a bounded test corpus. -/
theorem cegar_equivalent_brzozowski (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (hinj : Function.Injective code) (allowMarkers : Bool)
    (maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision .equivalent le left right target code allowMarkers maxRefinements
      abstractBounds = true ↔
      ∀ word, Regex.brzozowskiMatch Atom.test (core left) word =
        Regex.brzozowskiMatch Atom.test (core right) word := by
  rw [cegar_equivalent_eq_partial le left right target code hinj allowMarkers
    maxRefinements abstractBounds, RegexDecision.equivalent_brzozowski]

theorem bounded_complete_agreement (relation : Relation) (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (hinj : Function.Injective code) (allowMarkers : Bool) (maxRefinements : Nat)
    (budgets : Nat → Option Bounds) (abstractBounds : Bounds)
    (hdef : (RustSourceLoop.runBounded relation le left right target code allowMarkers
      maxRefinements budgets).report.answer.verdict ≠ .unknown) :
    (RustSourceLoop.runBounded relation le left right target code allowMarkers
      maxRefinements budgets).report.answer.verdict =
      (runComplete relation le left right target code allowMarkers maxRefinements
        abstractBounds).report.answer.verdict := by
  exact Policies.definitive_agreement
    (Answer.sound_verdict relation _ _ _
      (RustSourceLoop.runBounded_sound relation le left right target code hinj
        allowMarkers maxRefinements budgets))
    (Answer.sound_verdict relation _ _ _
      (runComplete_sound relation le left right target code hinj allowMarkers
        maxRefinements abstractBounds)) hdef
    (runComplete_definitive relation le left right target code allowMarkers
      maxRefinements abstractBounds)

/-- Target selection, marker allocation, normalization order, fuel and budgets
may differ. Definitive runs over the same source pair cannot disagree. -/
theorem bounded_definitive_agreement {m : Nat} (relation : Relation)
    (left right : Expr) (leA leB : Expr → Expr → Bool)
    (targetA : Fin n → Expr) (targetB : Fin m → Expr)
    (codeA : Fin n → Scalar) (codeB : Fin m → Scalar)
    (hinjA : Function.Injective codeA) (hinjB : Function.Injective codeB)
    (allowA allowB : Bool) (refinementsA refinementsB : Nat)
    (budgetsA budgetsB : Nat → Option Bounds)
    (hA : (RustSourceLoop.runBounded relation leA left right targetA codeA allowA
      refinementsA budgetsA).report.answer.verdict ≠ .unknown)
    (hB : (RustSourceLoop.runBounded relation leB left right targetB codeB allowB
      refinementsB budgetsB).report.answer.verdict ≠ .unknown) :
    (RustSourceLoop.runBounded relation leA left right targetA codeA allowA
      refinementsA budgetsA).report.answer.verdict =
      (RustSourceLoop.runBounded relation leB left right targetB codeB allowB
        refinementsB budgetsB).report.answer.verdict := by
  exact Policies.definitive_agreement
    (Answer.sound_verdict relation _ _ _
      (RustSourceLoop.runBounded_sound relation leA left right targetA codeA hinjA
        allowA refinementsA budgetsA))
    (Answer.sound_verdict relation _ _ _
      (RustSourceLoop.runBounded_sound relation leB left right targetB codeB hinjB
        allowB refinementsB budgetsB)) hA hB

/-- Source and binary-core abstraction need not commute, but their bounded
CEGAR runs agree whenever both verdicts are definitive. Their candidate pools,
scalar codes, gates, refinement fuel and budgets may all differ. No equality
of abstract probes, witnesses, or resource behavior is asserted. -/
theorem source_core_bounded_agreement (relation : Relation) (le : Expr → Expr → Bool)
    (left right : Expr) (target : Fin n → Expr) (code : Fin n → Scalar)
    (pool : List (Regex Atom)) (coreCode : CegarAbstraction.Marker pool → Scalar)
    (hinj : Function.Injective code) (hcoreInj : Function.Injective coreCode)
    (allowSource allowCore : Bool) (sourceRefinements coreRefinements : Nat)
    (sourceBudgets coreBudgets : Nat → Option Bounds)
    (hsource : (RustSourceLoop.runBounded relation le left right target code allowSource
      sourceRefinements sourceBudgets).report.answer.verdict ≠ .unknown)
    (hcore : (CegarEncoding.runScalarBounded relation Atom.test left.erase right.erase
      pool coreCode allowCore coreRefinements coreBudgets).answer.verdict ≠ .unknown) :
    (RustSourceLoop.runBounded relation le left right target code allowSource
      sourceRefinements sourceBudgets).report.answer.verdict =
      (CegarEncoding.runScalarBounded relation Atom.test left.erase right.erase
        pool coreCode allowCore coreRefinements coreBudgets).answer.verdict := by
  have hcoreSound : (CegarEncoding.runScalarBounded relation Atom.test left.erase right.erase
      pool coreCode allowCore coreRefinements coreBudgets).answer.Sound
      relation left.denote right.denote := by
    simpa only [Expr.erase_test_denote] using
      CegarEncoding.runScalarBounded_sound relation Atom.test left.erase right.erase
        pool coreCode hcoreInj allowCore coreRefinements coreBudgets
  exact Policies.definitive_agreement
    (Answer.sound_verdict relation _ _ _
      (RustSourceLoop.runBounded_sound relation le left right target code hinj
        allowSource sourceRefinements sourceBudgets))
    (Answer.sound_verdict relation _ _ _ hcoreSound) hsource hcore

end RegexRel.RustSourceAgreement
