module

public import RegexRel.MatchRelA4AssumptionsImage

@[expose] public section
namespace RegexRel.MatchRelA4BaseReport

open MatchJSON (Settings lit dec)

theorem source_assumptions_json_exact (cfg : Settings) :
    assumptionsJsonView ((runAssumptions pinnedAssumptions cfg).map String.toList) =
      MatchJSON.assumptions.emit cfg := by
  rw [pinned_assumptions_exact, assumption_strings_json_exact]

theorem source_assumptions_runtime_exact (cfg : Settings) (backend : RegexConfig.Backend)
    (mode : MatchOrient.Mode) :
    (invocationRuntime cfg backend mode).assumptions = .strings (runAssumptions pinnedAssumptions cfg) := by
  rw [pinned_assumptions_exact]
  rfl

private theorem decimal_two : dec 2 = ['2'] := by
  rw [dec, Nat.toDigits_of_lt_base (by decide)]
  simp

private theorem decimal_three : dec 3 = ['3'] := by
  rw [dec, Nat.toDigits_of_lt_base (by decide)]
  simp

theorem assumption_mutations_distinguished :
    let cfg : Settings := ⟨true, 2, 1, 3, false⟩
    (runAssumptions pinnedAssumptions cfg)[2]? = some "NFA and product-state limit is 2" ∧
    (runAssumptions wrongAssumptionField cfg)[2]? = some "NFA and product-state limit is 3" ∧
    (runAssumptions wrongAssumptionOrder cfg)[2]? = some "max_repeat is 3" := by
  change some (String.ofList ((lit "NFA and product-state limit is " ++ dec 2) ++ lit "")) = _ ∧
    some (String.ofList ((lit "NFA and product-state limit is " ++ dec 3) ++ lit "")) = _ ∧
    some (String.ofList ((lit "max_repeat is " ++ dec 3) ++ lit "")) = _
  rw [decimal_two, decimal_three]
  decide +kernel

end RegexRel.MatchRelA4BaseReport
