import RegexRel.OneReader.ClosedRouting

/-! Decide membership in the external census before dispatch. -/
namespace RegexRel.OneReader.ClosedRegistry

@[noinline] def callService
    (service : {n : String // n ∈ externalNames} → List Val → Store → Option (Val × Store))
    (n : String) (vs : List Val) (s : Store) : Option (Val × Store) :=
  if h : n ∈ externalNames then service ⟨n,h⟩ vs s else none

end RegexRel.OneReader.ClosedRegistry
