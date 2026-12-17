module

public import RegexRel.RustPublicAutomata
public import RegexRel.RustMinimizedBackend

@[expose] public section

namespace RegexRel.RustPublicMinimized

open RustNfaArena (Nfa Resources NfaWF interpret)
open RustSearchMachine (ProductQuery)
open RustMinimizedBackend (Stop BackendLimits OriginalTarget analyzeBinary analyzeEmpty)
open RustAntichainInclusion (preparedMachine)
open RustOrientation (Outcome Sound OrderClaim)
open RustPublicRoutes (witnessVerdict WitnessProperty)

def outcome : Stop → Outcome
  | .found word => .found word
  | .exhausted => .exhausted
  | .timeout => .timeout
  | .stateLimit => .stateLimit
  | .fuel | .invalidParent => .unsupported

def preparationOutcome : RustMinimizedBackend.PreparationStop → Outcome
  | .leftSubset .timeout | .rightSubset .timeout
  | .leftMoore .timeout | .rightMoore .timeout => .timeout
  | .leftSubset .stateLimit | .rightSubset .stateLimit => .stateLimit
  | _ => .unsupported

private theorem preparation_outcome_sound (language : Language Scalar)
    (issue : RustMinimizedBackend.PreparationStop) :
    Sound language .originalShortlex (preparationOutcome issue) := by
  cases issue with
  | leftSubset issue | rightSubset issue => cases issue <;> trivial
  | leftMoore issue | rightMoore issue => cases issue <;> trivial

def publicBinary {rs rt : Resources} {left right : Nfa}
    (leftValid : NfaWF rs left) (rightValid : NfaWF rt right) (kind : ProductQuery)
    (limits : BackendLimits) (fuelLeft fuelRight searchFuel : Nat) : Outcome :=
  match analyzeBinary kind (preparedMachine left) (preparedMachine right)
      (RustDeterminize.sourceLabelsFor leftValid) (RustDeterminize.sourceLabelsFor rightValid)
      limits fuelLeft fuelRight searchFuel with
  | .ok stop => outcome stop
  | .error issue => preparationOutcome issue

def publicEmpty {rs : Resources} {nfa : Nfa} (valid : NfaWF rs nfa)
    (limits : BackendLimits) (detFuel searchFuel : Nat) : Outcome :=
  match analyzeEmpty (preparedMachine nfa) (RustDeterminize.sourceLabelsFor valid)
      limits detFuel searchFuel with
  | .ok stop => outcome stop
  | .error issue => preparationOutcome issue

theorem outcome_sound (language : Language Scalar) (stop : Stop)
    (found : ∀ word, stop = .found word → WordOrder.IsMinimum language word)
    (exhausted : stop = .exhausted → ∀ word, word ∉ language) :
    Sound language .originalShortlex (outcome stop) := by
  cases stop with
  | found word =>
    have minimal := found word rfl
    exact ⟨⟨minimal.1,fun other member => WordOrder.length_le (minimal.2 other member)⟩,fun _ => minimal⟩
  | exhausted => exact exhausted rfl
  | timeout | stateLimit | fuel | invalidParent => trivial

theorem public_binary_sound {rs rt : Resources} {left right : Nfa}
    (leftValid : NfaWF rs left) (rightValid : NfaWF rt right) (kind : ProductQuery)
    (limits : BackendLimits) (fuelLeft fuelRight searchFuel : Nat) :
    let scope := OriginalTarget kind (interpret left leftValid).toMathlib.accepts
      (interpret right rightValid).toMathlib.accepts
    Sound scope .originalShortlex (publicBinary leftValid rightValid kind limits fuelLeft fuelRight searchFuel) := by
  dsimp only
  unfold publicBinary
  split
  next stop ran =>
    have proved := RustMinimizedBackend.backend_source_contract leftValid rightValid kind limits
      fuelLeft fuelRight searchFuel stop ran
    exact outcome_sound _ stop proved.1 proved.2
  next issue _ => exact preparation_outcome_sound _ issue

theorem public_empty_sound {rs : Resources} {nfa : Nfa} (valid : NfaWF rs nfa)
    (limits : BackendLimits) (detFuel searchFuel : Nat) :
    Sound (interpret nfa valid).toMathlib.accepts .originalShortlex
      (publicEmpty valid limits detFuel searchFuel) := by
  unfold publicEmpty
  split
  next stop ran =>
    have proved := RustMinimizedBackend.empty_source_contract valid limits detFuel searchFuel stop ran
    exact outcome_sound _ stop proved.1 proved.2
  next issue _ => exact preparation_outcome_sound _ issue

theorem public_verdict_sound {language : Language Scalar} {result : Outcome}
    (checked : Sound language .originalShortlex result) (positiveOnWitness : Bool) :
    Policies.Sound (WitnessProperty language positiveOnWitness) (witnessVerdict positiveOnWitness result) := by
  cases result with
  | found word =>
    cases positiveOnWitness
    · exact fun absent => absent word checked.1.1
    · exact ⟨word,checked.1.1⟩
  | exhausted =>
    cases positiveOnWitness
    · exact checked
    · exact fun ⟨word,member⟩ => checked word member
  | timeout | stateLimit | unsupported => trivial

end RegexRel.RustPublicMinimized
