module

public import RegexRel.MatchRelG3DispatchRefine

@[expose] public section
namespace RegexRel.MatchRelG3Dispatch

theorem factory_operand_mutations :
    capturedFactory.matchCall ⟨.automata, .derivatives, .auto⟩ "p" "s" =
      some ⟨.native .automata, .auto, "p", "s"⟩ ∧
    factoryAutomataToDerivative.matchCall ⟨.automata, .derivatives, .auto⟩ "p" "s" =
      some ⟨.native .derivative, .auto, "p", "s"⟩ ∧
    factoryAbstractionToDerivative.matchCall ⟨.abstraction, .automata, .reversed⟩ "p" "s" =
      some ⟨.abstraction .derivative, .reversed, "p", "s"⟩ ∧
    factorySwappedSubject.matchCall ⟨.automata, .derivatives, .forward⟩ "p" "s" =
      some ⟨.native .automata, .forward, "s", "p"⟩ ∧
    methodDerivativeToAntimirov.select (.native .derivative) = .overrides .antimirov := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem factory_distinguishes_native_from_wrapped_residual :
    (capturedFactory.backend .derivatives .automata).map capturedMethods.select =
      some (.overrides .brzozowski) ∧
    (capturedFactory.backend .antimirov .automata).map capturedMethods.select =
      some (.overrides .antimirov) ∧
    (capturedFactory.backend .abstraction .derivatives).map capturedMethods.select =
      some .inheritedNfa ∧
    (capturedFactory.backend .abstraction .antimirov).map capturedMethods.select =
      some .inheritedNfa := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end RegexRel.MatchRelG3Dispatch
