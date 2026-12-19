module

public import RegexRel.MatchRelD2MirRegLeavesCaptured

@[expose] public section
namespace RegexRel.MatchRelD2MirRegLeaves

open RustResidualAlgebra (Reg)
open MatchRelD2MirRegLeavesCaptured (star atom starChanged atomChanged epsilonChanged concatChanged
  altChanged captured_star_reuse captured_atom_drop captured_nullable_routes)

def capturedStar : Reg → Reg := star.run id .eps

def capturedAtom : List Interval → Reg := atom.run id .null List.isEmpty

def capturedNullable : Reg → Bool := MatchRelD2MirRegLeavesCaptured.nullable.run

theorem captured_star_exact (inner : Reg) : capturedStar inner = Reg.mkStar inner :=
  star_exact star captured_star_reuse id (fun _ => rfl) .eps rfl inner

theorem captured_atom_exact (ranges : List Interval) : capturedAtom ranges = Reg.mkAtom ranges :=
  atom_exact atom captured_atom_drop id (fun _ => rfl) .null rfl List.isEmpty (fun _ => rfl) ranges

theorem captured_nullable_exact (key : Reg) : capturedNullable key = RustResidualFrontier.nullable key :=
  nullable_exact _ captured_nullable_routes.1 captured_nullable_routes.2.1 captured_nullable_routes.2.2 key

theorem captured_nullable_language (key : Reg) : capturedNullable key = true ↔ [] ∈ key.denote := by
  rw [captured_nullable_exact]
  exact RustResidualFrontier.nullable_correct key

/-- The five admitted edits affect the exact returned Reg or nullability
    bit, including iterator short-circuiting on mixed nullable children. -/
theorem captures_distinguish_mutations :
    let inner : Reg := .star (.atom [⟨97, 97⟩])
    capturedStar inner = inner ∧ starChanged.run id .eps inner = .star inner ∧
      capturedAtom [] = .null ∧ atomChanged.run id .null List.isEmpty [] = .atom [] ∧
      capturedNullable .eps = true ∧ epsilonChanged.run .eps = false ∧
      capturedNullable (.concat [.eps, .null]) = false ∧ concatChanged.run (.concat [.eps, .null]) = true ∧
      capturedNullable (.alt [.eps, .null]) = true ∧ altChanged.run (.alt [.eps, .null]) = false := by
  decide +kernel

end RegexRel.MatchRelD2MirRegLeaves
