module

public import RegexRel.RustResidualCache

@[expose] public section

namespace RegexRel.MatchRelD1Hash

open RustResidualCache

/-- A hit comes from a matching structural key in the matching bucket. -/
theorem hit_witness {K V : Type} [DecidableEq K] (hash : K → UInt64) (key : K)
    (rows : List (Entry K V)) (value : V) (hit : lookup hash key rows = some value) :
    ∃ row ∈ rows, row.bucket = hash key ∧ row.key = key ∧ row.value = value := by
  induction rows with
  | nil => simp [lookup] at hit
  | cons row tail ih =>
      by_cases same : row.bucket = hash key ∧ row.key = key
      · exact ⟨row, List.mem_cons_self, same.1, same.2,
          Option.some.inj (by simpa only [lookup, ite_eq_left same] using hit)⟩
      · obtain ⟨other, mem, matchRow⟩ := ih (by simpa only [lookup, ite_eq_right same] using hit)
        exact ⟨other, List.mem_cons_of_mem _ mem, matchRow⟩

/-- A candidate with a different full key is skipped regardless of its hash. -/
theorem unequal_key_skipped {K V : Type} [DecidableEq K] (hash : K → UInt64) (key : K)
    (row : Entry K V) (rest : List (Entry K V)) (different : row.key ≠ key) :
    lookup hash key (row :: rest) = lookup hash key rest := by
  simp [lookup, different]

end RegexRel.MatchRelD1Hash
