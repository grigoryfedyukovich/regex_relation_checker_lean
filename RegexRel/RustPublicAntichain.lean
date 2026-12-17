module

public import RegexRel.RustPublicMinimized
public import RegexRel.RustAntichainOverlap

@[expose] public section

namespace RegexRel.RustPublicAntichain

open RustNfaArena (Nfa NfaWF Resources interpret)
open RustSearchMachine (ProductQuery)
open RustOrientation (Outcome Sound)
open RustMinimizedBackend (OriginalTarget prepared_nfa_language)
open RustAntichainInclusion (preparedMachine sourceLabels LayerClock)

def singleOutcome : RustAntichainInclusion.Stop → Outcome
  | .found word => .found word
  | .exhausted => .exhausted
  | .timeout => .timeout
  | .stateLimit => .stateLimit
  | .fuelLimit => .unsupported

def pairedOutcome : RustAntichainEquivalence.Stop → Outcome
  | .left word | .right word => .found word
  | .exhausted => .exhausted
  | .timeout => .timeout
  | .stateLimit => .stateLimit
  | .fuelLimit | .next => .unsupported

def run (kind : ProductQuery) (left right : Nfa) (cap fuel : Nat) (clock : LayerClock)
    (pairedClock : RustAntichainEquivalence.Clock) : Outcome :=
  let a := preparedMachine left
  let b := preparedMachine right
  let reps := RustDerivativeSearch.symbolic (sourceLabels left ++ sourceLabels right)
  match kind with
  | .inclusion => singleOutcome (RustAntichainInclusion.run a b reps cap clock fuel)
  | .overlap => singleOutcome (RustAntichainOverlap.check a b reps cap fuel clock)
  | .equivalence => pairedOutcome (RustAntichainEquivalence.check a b reps cap fuel pairedClock)

private theorem disagreement_exact {ra rb : Resources} {a b : Nfa} (awf : NfaWF ra a) (bwf : NfaWF rb b)
    (word : List Scalar) :
    RustAntichainInclusion.disagree (preparedMachine a) (preparedMachine b) word ↔
      word ∈ (interpret a awf).toMathlib.accepts ∧ word ∉ (interpret b bwf).toMathlib.accepts := by
  change ((preparedMachine a).toMachine.accepts word = true ∧
    (preparedMachine b).toMachine.accepts word = false) ↔ _
  exact and_congr (prepared_nfa_language awf word)
    (Bool.eq_false_iff.trans (not_congr (prepared_nfa_language bwf word)))

private theorem intersection_exact {ra rb : Resources} {a b : Nfa} (awf : NfaWF ra a) (bwf : NfaWF rb b)
    (word : List Scalar) :
    RustAntichainOverlap.Overlap (preparedMachine a) (preparedMachine b) word ↔
      word ∈ (interpret a awf).toMathlib.accepts ∧ word ∈ (interpret b bwf).toMathlib.accepts := by
  exact and_congr (prepared_nfa_language awf word) (prepared_nfa_language bwf word)

private theorem original_shortlex {first second : List Scalar}
    (ordered : RustSearchOrder.Shortlex first second) : WordOrder.ShortlexLE first second := by
  have mapped : StrictMono RustSearchOrder.scalars := by
    intro a b less
    apply List.lex_lt.mp
    have lexical := List.lex_lt.mpr less
    clear less
    induction lexical with
    | nil => exact .nil
    | rel h => exact .rel h
    | cons previous ih => exact .cons ih
  rcases ordered with shorter | ⟨same,lex⟩
  · exact Or.inl (by simpa only [RustSearchOrder.scalars,List.length_map] using shorter)
  · exact Or.inr ⟨by simpa only [RustSearchOrder.scalars,List.length_map] using same,mapped.le_iff_le.mp lex⟩

private theorem exact_minimum {L : Language Scalar} {word : List Scalar}
    (minimal : WordOrder.IsMinimum L word) : Sound L .originalShortlex (.found word) :=
  ⟨⟨minimal.1,fun other member => WordOrder.length_le (minimal.2 other member)⟩,fun _ => minimal⟩

theorem run_sound {ra rb : Resources} {a b : Nfa} (awf : NfaWF ra a) (bwf : NfaWF rb b)
    (kind : ProductQuery) (cap fuel : Nat) (clock : LayerClock) (pairedClock : RustAntichainEquivalence.Clock) :
    Sound (OriginalTarget kind (interpret a awf).toMathlib.accepts (interpret b bwf).toMathlib.accepts)
      .originalShortlex (run kind a b cap fuel clock pairedClock) := by
  let reps := RustDerivativeSearch.symbolic (sourceLabels a ++ sourceLabels b)
  let aa := preparedMachine a
  let bb := preparedMachine b
  cases kind with
  | inclusion =>
    change Sound _ _ (singleOutcome (RustAntichainInclusion.run aa bb reps cap clock fuel))
    have checked := RustAntichainInclusion.grouped_search_contract awf bwf cap clock fuel
    change RustAntichainInclusion.StopSound aa bb (RustAntichainInclusion.run aa bb reps cap clock fuel) at checked
    cases result : RustAntichainInclusion.run aa bb reps cap clock fuel with
    | found word =>
      rw [result] at checked
      exact exact_minimum ⟨(disagreement_exact awf bwf word).mp checked.1,
        fun other member => original_shortlex (checked.2 other ((disagreement_exact awf bwf other).mpr member))⟩
    | exhausted =>
      rw [result] at checked
      exact fun word member => checked word ((disagreement_exact awf bwf word).mpr member)
    | timeout | stateLimit | fuelLimit => trivial
  | overlap =>
    change Sound _ _ (singleOutcome (RustAntichainOverlap.check aa bb reps cap fuel clock))
    have checked := RustAntichainOverlap.check_sound aa bb reps
      (RustAntichainOverlap.product_partition awf bwf) cap fuel clock
    cases result : RustAntichainOverlap.check aa bb reps cap fuel clock with
    | found word =>
      rw [result] at checked
      exact exact_minimum ⟨(intersection_exact awf bwf word).mp checked.1,
        fun other member => original_shortlex (checked.2 other ((intersection_exact awf bwf other).mpr member))⟩
    | exhausted =>
      rw [result] at checked
      exact fun word member => checked word ((intersection_exact awf bwf word).mpr member)
    | timeout | stateLimit | fuelLimit => trivial
  | equivalence =>
    change Sound _ _ (pairedOutcome (RustAntichainEquivalence.check aa bb reps cap fuel pairedClock))
    have checked := RustAntichainEquivalence.check_sound aa bb reps
      (RustAntichainInclusion.source_partitions awf bwf)
      (RustAntichainEquivalence.reversed_partition awf bwf) cap fuel pairedClock
    have classified (word : List Scalar) :
        RustAntichainEquivalence.Difference aa bb word ↔
          word ∈ OriginalTarget .equivalence (interpret a awf).toMathlib.accepts (interpret b bwf).toMathlib.accepts := by
      unfold RustAntichainEquivalence.Difference
      rw [disagreement_exact awf bwf,disagreement_exact bwf awf]
      exact or_congr Iff.rfl and_comm
    cases result : RustAntichainEquivalence.check aa bb reps cap fuel pairedClock with
    | left word =>
      rw [result] at checked
      exact exact_minimum ⟨(classified word).mp (Or.inl checked.1),
        fun other member => original_shortlex (checked.2 other ((classified other).mpr member))⟩
    | right word =>
      rw [result] at checked
      exact exact_minimum ⟨(classified word).mp (Or.inr checked.1),
        fun other member => original_shortlex (checked.2 other ((classified other).mpr member))⟩
    | exhausted =>
      rw [result] at checked
      exact fun word member => checked word ((classified word).mpr member)
    | timeout | stateLimit | fuelLimit | next => trivial

end RegexRel.RustPublicAntichain
