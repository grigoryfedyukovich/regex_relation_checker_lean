module

public import RegexRel.RustPublicMinimized

@[expose] public section

namespace RegexRel.RustPublicMinimizedOrientation

open RustNfaArena (Nfa)
open RustSearchMachine (ProductQuery eNfa)
open RustReverseSearch (reversedNfa nfa_reversal_exact)
open RustPublicAutomata (Sides language)
open RustMinimizedBackend (OriginalTarget BackendLimits)
open RustPublicMinimized (publicBinary publicEmpty public_binary_sound public_empty_sound)
open RustOrientation (Outcome Sound OrderClaim mapReversed)

theorem reversed_side_language {nfa : Nfa} (sides : Sides nfa) :
    (eNfa (reversedNfa nfa) sides.reversed).accepts = (language sides).reverse := by
  ext word
  exact nfa_reversal_exact nfa sides.forward sides.reversed word

theorem original_target_reverse (kind : ProductQuery) (left right : Language Scalar) :
    OriginalTarget kind left.reverse right.reverse = (OriginalTarget kind left right).reverse := by
  ext word
  cases kind <;> rfl

def explicitBinary {left right : Nfa} (kind : ProductQuery) (a : Sides left) (b : Sides right)
    (reversed : Bool) (limits : BackendLimits) (fuelLeft fuelRight searchFuel : Nat) : Outcome :=
  if reversed then mapReversed
    (publicBinary a.reversed.wellFormed b.reversed.wellFormed kind limits fuelLeft fuelRight searchFuel)
  else publicBinary a.forward.wellFormed b.forward.wellFormed kind limits fuelLeft fuelRight searchFuel

theorem explicit_binary_sound {left right : Nfa} (kind : ProductQuery) (a : Sides left) (b : Sides right)
    (reversed : Bool) (limits : BackendLimits) (fuelLeft fuelRight searchFuel : Nat) :
    Sound (OriginalTarget kind (language a) (language b))
      (if reversed then .orientationSpecific else .originalShortlex)
      (explicitBinary kind a b reversed limits fuelLeft fuelRight searchFuel) := by
  cases reversed with
  | false => exact public_binary_sound a.forward.wellFormed b.forward.wellFormed kind limits fuelLeft fuelRight searchFuel
  | true =>
    have reversedSound := public_binary_sound a.reversed.wellFormed b.reversed.wellFormed kind limits
      fuelLeft fuelRight searchFuel
    change Sound (OriginalTarget kind (eNfa (reversedNfa left) a.reversed).accepts
      (eNfa (reversedNfa right) b.reversed).accepts) .originalShortlex _ at reversedSound
    rw [reversed_side_language a,reversed_side_language b,original_target_reverse] at reversedSound
    exact RustOrientation.reverse_preserves_shortest _ _
      (RustOrientation.weaken_order reversedSound (by intro wrong; cases wrong))

def explicitEmpty {nfa : Nfa} (sides : Sides nfa) (reversed : Bool) (limits : BackendLimits)
    (detFuel searchFuel : Nat) : Outcome :=
  if reversed then mapReversed (publicEmpty sides.reversed.wellFormed limits detFuel searchFuel)
  else publicEmpty sides.forward.wellFormed limits detFuel searchFuel

theorem explicit_empty_sound {nfa : Nfa} (sides : Sides nfa) (reversed : Bool) (limits : BackendLimits)
    (detFuel searchFuel : Nat) :
    Sound (language sides) (if reversed then .orientationSpecific else .originalShortlex)
      (explicitEmpty sides reversed limits detFuel searchFuel) := by
  cases reversed with
  | false => exact public_empty_sound sides.forward.wellFormed limits detFuel searchFuel
  | true =>
    have reversedSound := public_empty_sound sides.reversed.wellFormed limits detFuel searchFuel
    change Sound (eNfa (reversedNfa nfa) sides.reversed).accepts .originalShortlex _ at reversedSound
    rw [reversed_side_language sides] at reversedSound
    exact RustOrientation.reverse_preserves_shortest _ _
      (RustOrientation.weaken_order reversedSound (by intro wrong; cases wrong))

end RegexRel.RustPublicMinimizedOrientation
