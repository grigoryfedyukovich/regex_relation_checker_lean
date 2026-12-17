module

public import RegexRel.RustPublicMinimizedOrientation
public import RegexRel.RustPublicAntichain

@[expose] public section

namespace RegexRel.RustPublicBinaryOrientation

open RustNfaArena (Nfa)
open RustSearchMachine (ProductQuery eNfa)
open RustReverseSearch (reversedNfa)
open RustPublicAutomata (Sides language)
open RustMinimizedBackend (OriginalTarget BackendLimits)
open RustPublicMinimizedOrientation (explicitBinary explicit_binary_sound reversed_side_language original_target_reverse)
open RustOrientation (Attempt Budget Direction Engine Orientation Outcome Sound)

structure Observation where
  states : Nat
  transitions : Nat
  elapsed : Nat
  cost : Nat

def Observation.attempt (observed : Observation) (outcome : Outcome) : Attempt :=
  ⟨outcome, observed.states, observed.transitions, observed.elapsed, observed.cost⟩

def antichainAttempt (kind : ProductQuery) (left right : Nfa)
    (direction : Direction) (budget : Budget) (fuel : Nat)
    (clock : RustAntichainInclusion.LayerClock) (pairedClock : RustAntichainEquivalence.Clock) : Outcome :=
  match direction with
  | .forward => RustPublicAntichain.run kind left right budget.states fuel clock pairedClock
  | .reversed => RustOrientation.mapReversed
      (RustPublicAntichain.run kind (reversedNfa left) (reversedNfa right) budget.states fuel clock pairedClock)

theorem antichain_attempt_sound {left right : Nfa} (kind : ProductQuery) (a : Sides left) (b : Sides right)
    (direction : Direction) (budget : Budget) (fuel : Nat)
    (clock : RustAntichainInclusion.LayerClock) (pairedClock : RustAntichainEquivalence.Clock) :
    Sound (OriginalTarget kind (language a) (language b))
      (RustOrientation.capToClaims .originalShortlex .orientationSpecific direction)
      (antichainAttempt kind left right direction budget fuel clock pairedClock) := by
  cases direction with
  | forward =>
    exact RustPublicAntichain.run_sound a.forward.wellFormed b.forward.wellFormed kind budget.states fuel clock pairedClock
  | reversed =>
    have sound := RustPublicAntichain.run_sound a.reversed.wellFormed b.reversed.wellFormed kind
      budget.states fuel clock pairedClock
    change Sound (OriginalTarget kind (eNfa (reversedNfa left) a.reversed).accepts
      (eNfa (reversedNfa right) b.reversed).accepts) .originalShortlex _ at sound
    rw [reversed_side_language a, reversed_side_language b, original_target_reverse] at sound
    exact RustOrientation.reverse_preserves_shortest _ _
      (RustOrientation.weaken_order sound (by intro h; cases h))

/-- Bind scheduler attempts to the two budget-indexed searches. Resource observations are
provided at the boundary, and the witness theorem is independent of their accuracy. -/
def antichainEngine {left right : Nfa} (kind : ProductQuery) (a : Sides left) (b : Sides right)
    (fuel : Direction → Budget → Nat)
    (clock : Direction → Budget → RustAntichainInclusion.LayerClock)
    (pairedClock : Direction → Budget → RustAntichainEquivalence.Clock)
    (observe : Direction → Budget → Observation) :
    Engine (.binary (OriginalTarget kind (language a) (language b))) .originalShortlex .orientationSpecific where
  forward budget := (observe .forward budget).attempt
    (antichainAttempt kind left right .forward budget (fuel .forward budget) (clock .forward budget) (pairedClock .forward budget))
  reversed budget := (observe .reversed budget).attempt
    (antichainAttempt kind left right .reversed budget (fuel .reversed budget) (clock .reversed budget) (pairedClock .reversed budget))
  forwardSound budget := antichain_attempt_sound kind a b .forward budget _ _ _
  reversedSound budget := antichain_attempt_sound kind a b .reversed budget _ _ _

def minimizedEngine {left right : Nfa} (kind : ProductQuery) (a : Sides left) (b : Sides right)
    (limits : Direction → Budget → BackendLimits) (fuelLeft fuelRight searchFuel : Direction → Budget → Nat)
    (observe : Direction → Budget → Observation) :
    Engine (.binary (OriginalTarget kind (language a) (language b))) .originalShortlex .orientationSpecific where
  forward budget := (observe .forward budget).attempt (explicitBinary kind a b false (limits .forward budget)
    (fuelLeft .forward budget) (fuelRight .forward budget) (searchFuel .forward budget))
  reversed budget := (observe .reversed budget).attempt (explicitBinary kind a b true (limits .reversed budget)
    (fuelLeft .reversed budget) (fuelRight .reversed budget) (searchFuel .reversed budget))
  forwardSound budget := explicit_binary_sound kind a b false (limits .forward budget)
    (fuelLeft .forward budget) (fuelRight .forward budget) (searchFuel .forward budget)
  reversedSound budget := explicit_binary_sound kind a b true (limits .reversed budget)
    (fuelLeft .reversed budget) (fuelRight .reversed budget) (searchFuel .reversed budget)

theorem antichain_dispatch_contract {left right : Nfa} (kind : ProductQuery) (a : Sides left) (b : Sides right)
    (fuel : Direction → Budget → Nat)
    (clock : Direction → Budget → RustAntichainInclusion.LayerClock)
    (pairedClock : Direction → Budget → RustAntichainEquivalence.Clock)
    (observe : Direction → Budget → Observation) (orientation : Orientation) (budget : Budget) (elapsed : Nat) :
    Sound (OriginalTarget kind (language a) (language b))
      (RustOrientation.claimFor .binary orientation .originalShortlex .orientationSpecific)
      (RustOrientation.dispatch (antichainEngine kind a b fuel clock pairedClock observe) orientation budget elapsed).1.outcome :=
  RustOrientation.dispatch_and_metadata_contract _ _ _ _

theorem minimized_dispatch_contract {left right : Nfa} (kind : ProductQuery) (a : Sides left) (b : Sides right)
    (limits : Direction → Budget → BackendLimits) (fuelLeft fuelRight searchFuel : Direction → Budget → Nat)
    (observe : Direction → Budget → Observation) (orientation : Orientation) (budget : Budget) (elapsed : Nat) :
    Sound (OriginalTarget kind (language a) (language b))
      (RustOrientation.claimFor .binary orientation .originalShortlex .orientationSpecific)
      (RustOrientation.dispatch (minimizedEngine kind a b limits fuelLeft fuelRight searchFuel observe) orientation budget elapsed).1.outcome :=
  RustOrientation.dispatch_and_metadata_contract _ _ _ _

end RegexRel.RustPublicBinaryOrientation
