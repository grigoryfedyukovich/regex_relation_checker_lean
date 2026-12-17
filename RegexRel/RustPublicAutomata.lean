module

public import RegexRel.RustPublicAdmission
public import RegexRel.RustOrientationExhaustion

@[expose] public section

namespace RegexRel.RustPublicAutomata

open RustNfaArena (Nfa Resources NfaWF checkNfa checkNfa_iff)
open RustSearchMachine (ProductQuery Side eNfa)
open RustReverseSearch (reversedNfa)
open RustNfaBackend (relationLanguage)
open RustSearchFound (witnessLanguage)
open RustOrientation (Budget Orientation Request Sound claimFor dispatch)
open RustOrientationExhaustion (binaryEngine emptyEngine matchEngine)
open RustPublicRoutes (witnessVerdict WitnessProperty oriented_receipt_semantics)

structure Sides (nfa : Nfa) where
  forward : Side nfa
  reversed : Side (reversedNfa nfa)

def checkSides (resources : Resources) (nfa : Nfa) : Option (Sides nfa) :=
  if f : checkNfa resources nfa = true then
    if r : checkNfa resources (reversedNfa nfa) = true then
      let forward := (checkNfa_iff resources nfa).mp f
      let backward := (checkNfa_iff resources (reversedNfa nfa)).mp r
      some ⟨⟨resources,resources.stateSlots,forward,forward.stateSlots⟩,
        ⟨resources,resources.stateSlots,backward,backward.stateSlots⟩⟩
    else none
  else none

theorem admission_exact (resources : Resources) (nfa : Nfa) :
    (∃ sides, checkSides resources nfa = some sides) ↔
      NfaWF resources nfa ∧ NfaWF resources (reversedNfa nfa) := by
  rw [← checkNfa_iff,← checkNfa_iff]
  by_cases f : checkNfa resources nfa = true <;>
    by_cases r : checkNfa resources (reversedNfa nfa) = true <;> simp [checkSides,f,r]

def language {nfa : Nfa} (sides : Sides nfa) : Language Scalar :=
  (eNfa nfa sides.forward).accepts

theorem actual_binary_language (kind : ProductQuery) (left right : Nfa)
    (a : Sides left) (b : Sides right) :
    witnessLanguage (.product kind left right) (a.forward,b.forward) =
      relationLanguage kind (language a) (language b) := by
  ext word
  have sound := RustSearchFound.product_witness_language left right a.forward b.forward kind word
  cases kind with
  | overlap =>
    change _ ↔ word ∈ language a ∧ word ∈ language b
    exact sound
  | inclusion =>
    change _ ↔ word ∈ language a ∧ word ∉ language b
    exact sound
  | equivalence =>
    change _ ↔ (word ∈ language a ∧ word ∉ language b) ∨ (word ∈ language b ∧ word ∉ language a)
    simpa [and_comm,language] using sound

theorem binary_public_contract (kind : ProductQuery) (left right : Nfa)
    (a : Sides left) (b : Sides right)
    (forwardClock : Budget → RustSearchExpand.ObservationSupply)
    (reverseClock : Budget → List RustReverseFifoDriver.Observation)
    (spent : Bool → Budget → Nat) (cost : Bool → Budget → Nat → Nat → Nat)
    (orientation : Orientation) (cap : Budget) (elapsed : Nat) :
    let engine := binaryEngine kind left right a.forward b.forward a.reversed b.reversed
      forwardClock reverseClock spent cost
    let result := (dispatch engine orientation cap elapsed).1.outcome
    Sound (relationLanguage kind (language a) (language b)) .originalShortlex result ∧
      Policies.Sound (WitnessProperty (relationLanguage kind (language a) (language b)) (decide (kind = .overlap)))
        (witnessVerdict (decide (kind = .overlap)) result) := by
  dsimp only
  let engine := binaryEngine kind left right a.forward b.forward a.reversed b.reversed forwardClock reverseClock spent cost
  have exactLang : (Request.binary (witnessLanguage (.product kind left right) (a.forward,b.forward))).witnesses =
      relationLanguage kind (language a) (language b) := actual_binary_language kind left right a b
  refine ⟨?_,?_⟩
  · have checked := RustOrientation.dispatch_and_metadata_contract engine orientation cap elapsed
    have selected : claimFor .binary orientation .originalShortlex .originalShortlex = .originalShortlex := by
      cases orientation <;> rfl
    simpa only [exactLang,Request.path,selected] using checked
  · have checked := oriented_receipt_semantics engine orientation cap elapsed (decide (kind = .overlap))
    simpa only [exactLang] using checked

theorem unary_public_contract (nfa : Nfa) (sides : Sides nfa) (word : List Scalar)
    (clock : Bool → Budget → RustSearchExpand.ObservationSupply)
    (spent : Bool → Budget → Nat) (cost : Bool → Budget → Nat → Nat → Nat)
    (orientation : Orientation) (cap : Budget) (elapsed : Nat) :
    let empty := emptyEngine nfa sides.forward sides.reversed clock spent cost
    let member := matchEngine nfa sides.forward sides.reversed word clock spent cost
    Sound (language sides) (claimFor .empty orientation .originalShortlex .originalShortlex)
      (dispatch empty orientation cap elapsed).1.outcome ∧
    Sound (Request.membership (language sides) word).witnesses .originalShortlex
      (dispatch member orientation cap elapsed).1.outcome := by
  dsimp only
  refine ⟨RustOrientation.dispatch_and_metadata_contract
    (emptyEngine nfa sides.forward sides.reversed clock spent cost) orientation cap elapsed,?_⟩
  have sound := RustOrientation.dispatch_and_metadata_contract
    (matchEngine nfa sides.forward sides.reversed word clock spent cost) orientation cap elapsed
  cases orientation <;> exact sound

end RegexRel.RustPublicAutomata
